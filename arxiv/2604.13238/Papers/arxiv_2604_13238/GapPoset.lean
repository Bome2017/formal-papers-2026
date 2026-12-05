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

public import PaperLib.Combinatorics.Young.StepPoset
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import PaperLib.NumberTheory.NumericalSemigroup.Apery

/-!
# Gap Poset, Grid Projections, and Quadratic Form for Rational `dinv`

This module develops the foundational lattice-grid coordinates, poset order isomorphisms, row
projection operators, quadratic form $Q$, raw bilinear form $B'$, symmetrized bilinear form $B$,
and decreasing cone $C_{\mathbb{R}}$ for the gap set $G$ of a two-generator numerical semigroup
$\langle a, b \rangle$.

## Main declarations

- `Papers.arxiv_2604_13238.gridGapValue`, `Papers.arxiv_2604_13238.cellToGrid`,
  `Papers.arxiv_2604_13238.gridToCell`, `Papers.arxiv_2604_13238.gridGapSet`,
  `Papers.arxiv_2604_13238.cellGapValue`, `Papers.arxiv_2604_13238.gapDiagram`,
  `Papers.arxiv_2604_13238.gapMaxCell`, `Papers.arxiv_2604_13238.zero_zero_mem_of_ne_bot`,
  `Papers.arxiv_2604_13238.gapLe_gapMaxCell`: grid valuation $g(x, y) = ab - ax - by$ and
  realization of the gap set as a `YoungDiagram`.
- `Papers.arxiv_2604_13238.gapCellEquivGrid`,
  `Papers.arxiv_2604_13238.gapCellEquivStepPoset`, `Papers.arxiv_2604_13238.card_gapDiagram`,
  `Papers.arxiv_2604_13238.card_gapDiagram_eq_numericalGenus`,
  `Papers.arxiv_2604_13238.gapLe`, `Papers.arxiv_2604_13238.gapLe_iff_prod_le`,
  `Papers.arxiv_2604_13238.gapPosetOrderIso`,
  `Papers.arxiv_2604_13238.subdiagramEquivUpperSet`: bijection between subdiagrams of
  `gapDiagram a b` and upper sets in `YoungDiagram.StepPoset {a, b}`.
- `Papers.arxiv_2604_13238.gridArrow`, `Papers.arxiv_2604_13238.gridArrow_orientation`,
  `Papers.arxiv_2604_13238.projRow`, `Papers.arxiv_2604_13238.antiprojRow`,
  `Papers.arxiv_2604_13238.projRow_mem_gridGapSet_of_le`,
  `Papers.arxiv_2604_13238.figure1_projections_four_five`: arrows $i \to j$, row projections
  and antiprojections, extremal characterizations, and Figure 1 example at $(4, 5)$.
- `Papers.arxiv_2604_13238.kernelWeight`, `Papers.arxiv_2604_13238.gapRawBilin`,
  `Papers.arxiv_2604_13238.gapQuadForm`, `Papers.arxiv_2604_13238.gapBilinForm`,
  `Papers.arxiv_2604_13238.gapIndicator`, `Papers.arxiv_2604_13238.decreasingCone`:
  quadratic form $Q$, bilinear forms $B', B$, indicator vectors, and the decreasing cone
  $C_{\mathbb{R}}$.

## Source correspondence

Source file: `quadratic-form-dinv.tex`

- Section 1 (Equation (1), lines 41–77, 90–96): `gridGapValue`, `gapDiagram`,
  `gapCellEquivGrid`, `gapCellEquivStepPoset`, `card_gapDiagram`, `gapLe`, `gapLe_iff_prod_le`,
  `gapPosetOrderIso`, `subdiagramEquivUpperSet`, `kernelWeight`, `gapRawBilin`, `gapQuadForm`,
  `gapBilinForm`, `gapIndicator`, `decreasingCone`.
- Section 2 (Figure 1, lines 124–166): `gridArrow`, `gridArrow_orientation`,
  `projRow`, `antiprojRow`, `existsUnique_gridArrow_row`, `existsUnique_row_gridArrow`,
  `projRow_least_val`, `antiprojRow_greatest_val`, `projRow_mem_gridGapSet_of_le`,
  `figure1_projections_four_five`.
- Section 4 (lines 340–353): `eq_associated_of_isSymm_of_diag_eq`, `gapBilinForm_isSymm`,
  `gapBilinForm_self`, `gapBilinForm_apply_eq_polar`, `gapBilinForm_apply_eq_symmetrize`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_13238

/-- Finite-type instance on cells of any `YoungDiagram`, inherited from `D.cells`. -/
instance instFintypeYoungDiagram (D : YoungDiagram) : Fintype ↥D :=
  inferInstanceAs (Fintype ↥D.cells)

/-! ### Grid coordinates and gap Young diagram -/

/-- Value function $g(x, y) = ab - ax - by$ on $\mathbb{Z}^2$ for parameters $(a, b)$. -/
def gridGapValue (a b : ℕ) (p : ℤ × ℤ) : ℤ :=
  (a : ℤ) * b - a * p.1 - b * p.2

/-- Definitional unfolding of `Papers.arxiv_2604_13238.gridGapValue`. -/
theorem gridGapValue_def (a b : ℕ) (p : ℤ × ℤ) :
    gridGapValue a b p = (a : ℤ) * b - a * p.1 - b * p.2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2604_13238.gridGapValue` on pairs. -/
@[simp, grind =]
theorem gridGapValue_apply (a b : ℕ) (x y : ℤ) :
    gridGapValue a b (x, y) = (a : ℤ) * b - a * x - b * y :=
  rfl

/-- Translation identity for `Papers.arxiv_2604_13238.gridGapValue` under shifting both
points by `d`. -/
theorem gridGapValue_sub_add_shift (a b : ℕ) (i j d : ℤ × ℤ) :
    gridGapValue a b (j + d) - gridGapValue a b (i + d) =
      gridGapValue a b j - gridGapValue a b i := by
  simp only [gridGapValue, Prod.fst_add, Prod.snd_add]; ring

/-- Map a Young-diagram cell `(i, j)` (row `i`, column `j`) to grid coordinates `(j + 1, i + 1)`
in $\mathbb{Z}^2$ (`+x` east, `+y` north). -/
def cellToGrid (c : ℕ × ℕ) : ℤ × ℤ :=
  ((c.2 : ℤ) + 1, (c.1 : ℤ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.cellToGrid`. -/
theorem cellToGrid_def (c : ℕ × ℕ) :
    cellToGrid c = ((c.2 : ℤ) + 1, (c.1 : ℤ) + 1) :=
  rfl

/-- First (eastward `x`) coordinate of `Papers.arxiv_2604_13238.cellToGrid`. -/
@[simp, grind =]
theorem cellToGrid_fst (c : ℕ × ℕ) : (cellToGrid c).1 = (c.2 : ℤ) + 1 := rfl

/-- Second (northward `y`) coordinate of `Papers.arxiv_2604_13238.cellToGrid`. -/
@[simp, grind =]
theorem cellToGrid_snd (c : ℕ × ℕ) : (cellToGrid c).2 = (c.1 : ℤ) + 1 := rfl

/-- `Papers.arxiv_2604_13238.cellToGrid` is injective. -/
theorem cellToGrid_injective : Function.Injective cellToGrid := by
  intro c₁ c₂ h
  have h1 : ((c₁.2 : ℤ) + 1) = (c₂.2 : ℤ) + 1 := congrArg Prod.fst h
  have h2 : ((c₁.1 : ℤ) + 1) = (c₂.1 : ℤ) + 1 := congrArg Prod.snd h
  ext <;> omega

/-- Inverse map from first-quadrant integer grid points `(x, y)` to Young-diagram cells
`(y - 1, x - 1)`. -/
def gridToCell (p : ℤ × ℤ) : ℕ × ℕ :=
  ((p.2 - 1).toNat, (p.1 - 1).toNat)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.gridToCell`. -/
theorem gridToCell_def (p : ℤ × ℤ) :
    gridToCell p = ((p.2 - 1).toNat, (p.1 - 1).toNat) :=
  rfl

/-- Evaluation of `Papers.arxiv_2604_13238.gridToCell` on pairs. -/
@[simp, grind =]
theorem gridToCell_apply (x y : ℤ) :
    gridToCell (x, y) = ((y - 1).toNat, (x - 1).toNat) :=
  rfl

/-- Left inverse relation `gridToCell (cellToGrid c) = c`. -/
@[simp, grind =]
theorem gridToCell_cellToGrid (c : ℕ × ℕ) : gridToCell (cellToGrid c) = c := by
  ext <;> simp [gridToCell, cellToGrid]

/-- Right inverse relation `cellToGrid (gridToCell p) = p` on `1 ≤ p.1 ∧ 1 ≤ p.2`. -/
@[simp]
theorem cellToGrid_gridToCell {p : ℤ × ℤ} (hp1 : 1 ≤ p.1) (hp2 : 1 ≤ p.2) :
    cellToGrid (gridToCell p) = p := by
  ext <;> simp [cellToGrid, gridToCell] <;> omega

/-- Grid gap set `{(x, y) ∈ ℤ_{≥ 1}^2 : g(x, y) > 0}`. -/
def gridGapSet (a b : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 0 < gridGapValue a b p}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.gridGapSet`. -/
theorem gridGapSet_def (a b : ℕ) :
    gridGapSet a b = {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 0 < gridGapValue a b p} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.gridGapSet`. -/
@[simp, grind =]
theorem mem_gridGapSet_iff (a b : ℕ) {p : ℤ × ℤ} :
    p ∈ gridGapSet a b ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 0 < gridGapValue a b p :=
  Iff.rfl

/-- Natural-number gap value `cellGapValue a b c` of a cell `c : ℕ × ℕ`. -/
def cellGapValue (a b : ℕ) (c : ℕ × ℕ) : ℕ :=
  (gridGapValue a b (cellToGrid c)).toNat

/-- Definitional unfolding of `Papers.arxiv_2604_13238.cellGapValue`. -/
theorem cellGapValue_def (a b : ℕ) (c : ℕ × ℕ) :
    cellGapValue a b c = (gridGapValue a b (cellToGrid c)).toNat :=
  rfl

/-- Coercion of `Papers.arxiv_2604_13238.cellGapValue` to `ℤ` when the grid value is positive.
-/
@[simp, grind =]
theorem intCast_cellGapValue {a b : ℕ} {c : ℕ × ℕ}
    (hc : 0 < gridGapValue a b (cellToGrid c)) :
    (cellGapValue a b c : ℤ) = gridGapValue a b (cellToGrid c) := by
  rw [cellGapValue_def, Int.toNat_of_nonneg hc.le]

private theorem fst_lt_and_snd_lt_of_gridGapValue_pos {a b : ℕ} {c : ℕ × ℕ}
    (hc : 0 < gridGapValue a b (cellToGrid c)) :
    c.1 < a ∧ c.2 < b := by
  rw [gridGapValue_def, cellToGrid_def] at hc
  dsimp only at hc
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, zero_mul, zero_sub] at hc
    have hnn : (0 : ℤ) ≤ (b : ℤ) * ((c.1 : ℤ) + 1) :=
      mul_nonneg (Int.natCast_nonneg b) (by omega)
    linarith
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [Nat.cast_zero, mul_zero, zero_sub] at hc
    have hnn : (0 : ℤ) ≤ (a : ℤ) * ((c.2 : ℤ) + 1) :=
      mul_nonneg (Int.natCast_nonneg a) (by omega)
    linarith
  have h1 : (b : ℤ) * ((c.1 : ℤ) + 1) < (a : ℤ) * b := by nlinarith
  have h2 : (a : ℤ) * ((c.2 : ℤ) + 1) < (a : ℤ) * b := by nlinarith
  have hc1 : (c.1 : ℤ) + 1 < a := by nlinarith
  have hc2 : (c.2 : ℤ) + 1 < b := by nlinarith
  exact ⟨by omega, by omega⟩

/-- The gap set realized as a `YoungDiagram` whose cells correspond via `(i, j) ↦ (j + 1, i + 1)`
to `{(x, y) ∈ ℤ_{≥ 1}^2 : ab - ax - by > 0}`. -/
def gapDiagram (a b : ℕ) : YoungDiagram where
  cells := (Finset.range a ×ˢ Finset.range b).filter
    (fun c ↦ 0 < gridGapValue a b (cellToGrid c))
  isLowerSet := by
    intro c₁ c₂ hle hc₁
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc₁ ⊢
    have hval : gridGapValue a b (cellToGrid c₁) ≤ gridGapValue a b (cellToGrid c₂) := by
      simp only [gridGapValue_def, cellToGrid_def]
      have h1 : c₂.1 ≤ c₁.1 := hle.1
      have h2 : c₂.2 ≤ c₁.2 := hle.2
      nlinarith
    have hpos : 0 < gridGapValue a b (cellToGrid c₂) := lt_of_lt_of_le hc₁.2 hval
    exact ⟨fst_lt_and_snd_lt_of_gridGapValue_pos hpos, hpos⟩

/-- Membership characterization for `Papers.arxiv_2604_13238.gapDiagram`. -/
@[simp, grind =]
theorem mem_gapDiagram_iff {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ gapDiagram a b ↔ 0 < gridGapValue a b (cellToGrid c) := by
  change c ∈ (gapDiagram a b).cells ↔ _
  simp only [gapDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fst_lt_and_snd_lt_of_gridGapValue_pos h, h⟩⟩

/-- Row bound `c.1 < a` for cells of `gapDiagram a b`. -/
theorem gapDiagram_fst_lt {a b : ℕ} {c : ℕ × ℕ} (hc : c ∈ gapDiagram a b) : c.1 < a :=
  (fst_lt_and_snd_lt_of_gridGapValue_pos (mem_gapDiagram_iff.mp hc)).1

/-- Column bound `c.2 < b` for cells of `gapDiagram a b`. -/
theorem gapDiagram_snd_lt {a b : ℕ} {c : ℕ × ℕ} (hc : c ∈ gapDiagram a b) : c.2 < b :=
  (fst_lt_and_snd_lt_of_gridGapValue_pos (mem_gapDiagram_iff.mp hc)).2

/-- Positivity of `cellGapValue a b c` for every `c ∈ gapDiagram a b`. -/
theorem cellGapValue_pos_of_mem {a b : ℕ} {c : ℕ × ℕ} (hc : c ∈ gapDiagram a b) :
    0 < cellGapValue a b c := by
  have h := mem_gapDiagram_iff.mp hc
  rw [cellGapValue_def]; omega

/-- Canonical equivalence between `↥(gapDiagram a b)` and `gridGapSet a b`. -/
def gapCellEquivGrid (a b : ℕ) : ↥(gapDiagram a b) ≃ gridGapSet a b where
  toFun c :=
    ⟨cellToGrid c.1, (mem_gridGapSet_iff a b).mpr
      ⟨by dsimp [cellToGrid]; omega, by dsimp [cellToGrid]; omega,
        mem_gapDiagram_iff.mp c.2⟩⟩
  invFun p :=
    ⟨gridToCell p.1, mem_gapDiagram_iff.mpr (by
      rcases (mem_gridGapSet_iff a b).mp p.2 with ⟨hp1, hp2, hpos⟩
      rwa [cellToGrid_gridToCell hp1 hp2])⟩
  left_inv c := Subtype.ext (gridToCell_cellToGrid c.1)
  right_inv p := Subtype.ext (by
    rcases (mem_gridGapSet_iff a b).mp p.2 with ⟨hp1, hp2, _⟩
    exact cellToGrid_gridToCell hp1 hp2)

/-- Forward evaluation of `Papers.arxiv_2604_13238.gapCellEquivGrid`. -/
@[simp, grind =]
theorem gapCellEquivGrid_apply (a b : ℕ) (c : ↥(gapDiagram a b)) :
    (gapCellEquivGrid a b c).1 = cellToGrid c.1 := rfl

/-- Inverse evaluation of `Papers.arxiv_2604_13238.gapCellEquivGrid`. -/
@[simp, grind =]
theorem gapCellEquivGrid_symm_apply (a b : ℕ) (p : gridGapSet a b) :
    ((gapCellEquivGrid a b).symm p).1 = gridToCell p.1 := rfl

/-- For `1 < a < b`, `(0, 0)` belongs to `gapDiagram a b` and is the unique maximal element of
`(G, ⪯)` at the southwest corner. -/
def gapMaxCell (a b : ℕ) (ha : 1 < a) (hab : a < b) : ↥(gapDiagram a b) :=
  ⟨(0, 0), mem_gapDiagram_iff.mpr (by
    simp only [gridGapValue_def, cellToGrid_def, Nat.cast_zero, zero_add, mul_one]
    have ha' : (2 : ℤ) ≤ a := by omega
    have hb' : (3 : ℤ) ≤ b := by omega
    nlinarith)⟩

/-- Underlying coordinates of `Papers.arxiv_2604_13238.gapMaxCell`. -/
@[simp, grind =]
theorem coe_gapMaxCell (a b : ℕ) (ha : 1 < a) (hab : a < b) :
    (gapMaxCell a b ha hab).1 = (0, 0) := rfl

/-- Every nonempty Young diagram contains `(0, 0)`. -/
theorem zero_zero_mem_of_ne_bot {D : YoungDiagram} (hD : D ≠ ⊥) : (0, 0) ∈ D := by
  have hne : D.cells.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hD (YoungDiagram.ext hempty)
  rcases hne with ⟨c, hc⟩
  exact D.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc

/-- When `1 < a < b`, the gap Young diagram has strictly positive cardinality. -/
theorem gapDiagram_card_pos {a b : ℕ} (ha : 1 < a) (hab : a < b) :
    0 < (gapDiagram a b).cells.card :=
  Finset.card_pos.mpr ⟨(0, 0), (gapMaxCell a b ha hab).2⟩

/-! ### Poset isomorphism with `YoungDiagram.StepPoset` and genus formula -/

/-- Every cell of `gapDiagram a b` has its gap value in `YoungDiagram.stepComplementSet {a, b}`
whenever `0 < a` and `a.Coprime b`. -/
theorem cellGapValue_mem_stepComplementSet {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b)
    {c : ℕ × ℕ} (hc : c ∈ gapDiagram a b) :
    cellGapValue a b c ∈ YoungDiagram.stepComplementSet ({a, b} : Set ℕ) := by
  rw [YoungDiagram.mem_stepComplementSet_pair_iff]
  refine ⟨cellGapValue_pos_of_mem hc, fun u v huv ↦ ?_⟩
  have hcast : ((u : ℤ) * a + v * b) =
      (a : ℤ) * b - a * ((c.2 : ℤ) + 1) - b * ((c.1 : ℤ) + 1) := by
    have hval := intCast_cellGapValue (mem_gapDiagram_iff.mp hc)
    rw [← huv] at hval
    simpa [gridGapValue_def, cellToGrid_def] using hval
  have hsum : (a : ℤ) * ((c.2 : ℤ) + 1 + u) + b * ((c.1 : ℤ) + 1 + v) = (a : ℤ) * b := by
    nlinarith
  have hdvd : (a : ℤ) ∣ (b : ℤ) * ((c.1 : ℤ) + 1 + v) :=
    ⟨(b : ℤ) - ((c.2 : ℤ) + 1 + u), by nlinarith⟩
  obtain ⟨k, hk⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left hdvd
  have hkpos : 1 ≤ k := by
    by_contra hkle
    have hk0 : k ≤ 0 := by omega
    have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    nlinarith
  have hbig : (a : ℤ) * b ≤ b * ((c.1 : ℤ) + 1 + v) := by
    have : (a : ℤ) ≤ (c.1 : ℤ) + 1 + v := by nlinarith
    nlinarith
  have hpos1 : (0 : ℤ) < (a : ℤ) * ((c.2 : ℤ) + 1 + u) := by nlinarith
  omega

/-- Every gap `m ∈ YoungDiagram.stepComplementSet {a, b}` is uniquely realized by a cell of
`gapDiagram a b`. -/
theorem existsUnique_cell_of_mem_stepComplementSet {a b : ℕ} (hb : 0 < b)
    (hcop : a.Coprime b) {m : ℕ}
    (hm : m ∈ YoungDiagram.stepComplementSet ({a, b} : Set ℕ)) :
    ∃! c : ↥(gapDiagram a b), cellGapValue a b c.1 = m := by
  have hmem := YoungDiagram.mem_stepComplementSet_pair_iff.mp hm
  have hiscop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set t : ℤ := -(m : ℤ) * Nat.gcdA a b
  set x₁ : ℤ := t % (b : ℤ)
  set q : ℤ := t / (b : ℤ)
  have hbZ : (0 : ℤ) < b := by omega
  have hdiv : (b : ℤ) * q + x₁ = t := Int.mul_ediv_add_emod t b
  have hx1_nonneg : 0 ≤ x₁ := Int.emod_nonneg t hbZ.ne'
  have hx1_lt : x₁ < b := Int.emod_lt_of_pos t hbZ
  have hx1_ne0 : x₁ ≠ 0 := by
    intro hx0
    rw [hx0, add_zero] at hdiv
    have hcop_ba : IsCoprime (b : ℤ) (Nat.gcdA a b) := ⟨Nat.gcdB a b, a, by nlinarith⟩
    have hdvd_m : (b : ℤ) ∣ (m : ℤ) :=
      dvd_neg.mp (hcop_ba.dvd_of_dvd_mul_right ⟨q, hdiv.symm⟩)
    obtain ⟨k, hk⟩ := hdvd_m
    have hk_nn : 0 ≤ k := by nlinarith
    exact hmem.2 0 k.toNat (by zify; rw [Int.toNat_of_nonneg hk_nn]; linarith)
  have hx1_pos : 1 ≤ x₁ := by omega
  set y₁ : ℤ := (a : ℤ) + q * a - (m : ℤ) * Nat.gcdB a b
  have hgap_eq : (a : ℤ) * b - a * x₁ - b * y₁ = (m : ℤ) := by
    have ha_t : (a : ℤ) * t + b * (-(m : ℤ) * Nat.gcdB a b) = -(m : ℤ) := by
      calc (a : ℤ) * (-(m : ℤ) * Nat.gcdA a b) + b * (-(m : ℤ) * Nat.gcdB a b)
          = -(m : ℤ) * ((a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b) := by ring
        _ = -(m : ℤ) := by rw [← hbez, mul_one]
    calc (a : ℤ) * b - a * x₁ - b * y₁
        = (a : ℤ) * b - a * (t - b * q) - b * ((a : ℤ) + q * a - (m : ℤ) * Nat.gcdB a b) := by
          rw [show x₁ = t - b * q by omega]
      _ = -((a : ℤ) * t + b * (-(m : ℤ) * Nat.gcdB a b)) := by ring
      _ = (m : ℤ) := by rw [ha_t]; ring
  have hy1_pos : 1 ≤ y₁ := by
    by_contra hyle
    have hy0 : y₁ ≤ 0 := by omega
    have hu_nn : (0 : ℤ) ≤ (b : ℤ) - x₁ := by omega
    have hv_nn : (0 : ℤ) ≤ -y₁ := by omega
    exact hmem.2 ((b : ℤ) - x₁).toNat (-y₁).toNat
      (by zify; rw [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith)
  let c₀ : ℕ × ℕ := ((y₁ - 1).toNat, (x₁ - 1).toNat)
  have hc₀_grid : cellToGrid c₀ = (x₁, y₁) := by
    ext <;> simp only [c₀, cellToGrid_def] <;> omega
  have hc₀_mem : c₀ ∈ gapDiagram a b := by
    rw [mem_gapDiagram_iff, hc₀_grid, gridGapValue_apply, hgap_eq]
    exact Int.natCast_pos.mpr hmem.1
  have hc₀_val : cellGapValue a b c₀ = m := by
    rw [cellGapValue_def, hc₀_grid, gridGapValue_apply, hgap_eq, Int.toNat_natCast]
  refine ⟨⟨c₀, hc₀_mem⟩, hc₀_val, fun ⟨c, hc⟩ hval ↦ Subtype.ext ?_⟩
  have hval_eq : gridGapValue a b (cellToGrid c) = gridGapValue a b (cellToGrid c₀) := by
    have h1 := intCast_cellGapValue (mem_gapDiagram_iff.mp hc)
    have h2 := intCast_cellGapValue (mem_gapDiagram_iff.mp hc₀_mem)
    have hN : (cellGapValue a b c : ℤ) = (cellGapValue a b c₀ : ℤ) := by
      exact_mod_cast hval.trans hc₀_val.symm
    linarith
  have hc_lt := fst_lt_and_snd_lt_of_gridGapValue_pos (mem_gapDiagram_iff.mp hc)
  have hc0_lt := fst_lt_and_snd_lt_of_gridGapValue_pos (mem_gapDiagram_iff.mp hc₀_mem)
  have hrel : (a : ℤ) * ((c.2 : ℤ) - c₀.2) = b * ((c₀.1 : ℤ) - c.1) := by
    simp only [gridGapValue_def, cellToGrid_def] at hval_eq; linarith
  obtain ⟨r, hr⟩ := hiscop.symm.dvd_of_dvd_mul_left ⟨(c₀.1 : ℤ) - c.1, hrel⟩
  have hr0 : r = 0 := by
    by_contra hrne
    rcases Int.lt_or_gt_of_ne hrne with hlt | hgt
    · have : r ≤ -1 := by omega
      have : (c.2 : ℤ) - c₀.2 ≤ -(b : ℤ) := by nlinarith
      omega
    · have : 1 ≤ r := by omega
      have : (b : ℤ) ≤ (c.2 : ℤ) - c₀.2 := by nlinarith
      omega
  rw [hr0, mul_zero] at hr
  have hx_eq : c.2 = c₀.2 := by omega
  have hy_eq : c.1 = c₀.1 := by
    have h0 : (b : ℤ) * ((c₀.1 : ℤ) - c.1) = 0 := by rw [← hrel, hx_eq]; ring
    rcases mul_eq_zero.mp h0 with hb0 | hy0 <;> omega
  ext <;> assumption

/-- Canonical bijection between `↥(gapDiagram a b)` and `YoungDiagram.StepPoset {a, b}` for
positive coprime `a, b`. -/
noncomputable def gapCellEquivStepPoset {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    ↥(gapDiagram a b) ≃ YoungDiagram.StepPoset ({a, b} : Set ℕ) :=
  Equiv.ofBijective
    (fun c ↦ ⟨cellGapValue a b c.1, cellGapValue_mem_stepComplementSet ha hcop c.2⟩)
    ⟨fun c₁ c₂ h ↦ by
      have heq : cellGapValue a b c₁.1 = cellGapValue a b c₂.1 :=
        congrArg YoungDiagram.StepPoset.val h
      exact (existsUnique_cell_of_mem_stepComplementSet hb hcop
        (cellGapValue_mem_stepComplementSet ha hcop c₁.2)).unique rfl heq.symm,
    fun x ↦ by
      obtain ⟨c, hc, _⟩ := existsUnique_cell_of_mem_stepComplementSet hb hcop x.mem
      exact ⟨c, YoungDiagram.StepPoset.ext hc⟩⟩

/-- Forward value of `Papers.arxiv_2604_13238.gapCellEquivStepPoset`. -/
@[simp, grind =]
theorem gapCellEquivStepPoset_apply {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (c : ↥(gapDiagram a b)) :
    (gapCellEquivStepPoset ha hb hcop c).val = cellGapValue a b c.1 := rfl

/-- Inverse value property of `Papers.arxiv_2604_13238.gapCellEquivStepPoset`. -/
@[simp, grind =]
theorem cellGapValue_gapCellEquivStepPoset_symm {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (x : YoungDiagram.StepPoset ({a, b} : Set ℕ)) :
    cellGapValue a b ((gapCellEquivStepPoset ha hb hcop).symm x).1 = x.val := by
  have h := congrArg YoungDiagram.StepPoset.val
    ((gapCellEquivStepPoset ha hb hcop).apply_symm_apply x)
  simpa only [gapCellEquivStepPoset_apply] using h

/-- `stepComplementSet {a, b}` coincides with `(closure {a, b}).numericalGaps`. -/
theorem stepComplementSet_pair_eq_numericalGaps (a b : ℕ) :
    YoungDiagram.stepComplementSet ({a, b} : Set ℕ) =
      (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGaps := by
  ext m
  rw [YoungDiagram.mem_stepComplementSet_iff, AddSubmonoid.mem_numericalGaps]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.pos_of_ne_zero (fun hm0 ↦ h (hm0 ▸ zero_mem _)), h⟩⟩

/-- The cardinality of `gapDiagram a b` equals the numerical genus of `⟨a, b⟩`. -/
theorem card_gapDiagram_eq_numericalGenus {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    (gapDiagram a b).cells.card = (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus := by
  rw [AddSubmonoid.numericalGenus_def, ← stepComplementSet_pair_eq_numericalGaps a b]
  have hcard1 : (gapDiagram a b).cells.card = Nat.card ↥(gapDiagram a b) := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_coe (gapDiagram a b).cells).symm
  have hcard2 : Nat.card ↥(gapDiagram a b) = Nat.card (YoungDiagram.StepPoset ({a, b} : Set ℕ)) :=
    Nat.card_congr (gapCellEquivStepPoset ha hb hcop)
  have e : YoungDiagram.StepPoset ({a, b} : Set ℕ) ≃
      YoungDiagram.stepComplementSet ({a, b} : Set ℕ) :=
    { toFun := fun x ↦ ⟨x.val, x.mem⟩
      invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard3 : Nat.card (YoungDiagram.StepPoset ({a, b} : Set ℕ)) =
      (YoungDiagram.stepComplementSet ({a, b} : Set ℕ)).ncard := by
    rw [Nat.card_congr e, Nat.card_coe_set_eq]
  rw [hcard1, hcard2, hcard3]

/-- Sylvester's formula for the number of cells in `gapDiagram a b`:
`|(gapDiagram a b)| = (a - 1) * (b - 1) / 2`. -/
theorem card_gapDiagram {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    (gapDiagram a b).cells.card = (a - 1) * (b - 1) / 2 := by
  rw [card_gapDiagram_eq_numericalGenus ha hb hcop,
    AddSubmonoid.numericalGenus_closure_pair ha hb hcop]

/-- Poset order $i \preceq j \iff g(j) - g(i) \in \langle a, b \rangle$ on cells of
`gapDiagram a b`. -/
def gapLe (a b : ℕ) (c₁ c₂ : ↥(gapDiagram a b)) : Prop :=
  cellGapValue a b c₁.1 ≤ cellGapValue a b c₂.1 ∧
    cellGapValue a b c₂.1 - cellGapValue a b c₁.1 ∈ AddSubmonoid.closure ({a, b} : Set ℕ)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.gapLe`. -/
theorem gapLe_def (a b : ℕ) (c₁ c₂ : ↥(gapDiagram a b)) :
    gapLe a b c₁ c₂ ↔
      cellGapValue a b c₁.1 ≤ cellGapValue a b c₂.1 ∧
        cellGapValue a b c₂.1 - cellGapValue a b c₁.1 ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2604_13238.gapLe`. -/
@[simp, grind =]
theorem gapLe_iff (a b : ℕ) (c₁ c₂ : ↥(gapDiagram a b)) :
    gapLe a b c₁ c₂ ↔
      cellGapValue a b c₁.1 ≤ cellGapValue a b c₂.1 ∧
        cellGapValue a b c₂.1 - cellGapValue a b c₁.1 ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
  Iff.rfl

/-- Compatibility of `gapLe` with `YoungDiagram.StepPoset` order via `gapCellEquivStepPoset`. -/
theorem gapLe_iff_stepPoset_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (c₁ c₂ : ↥(gapDiagram a b)) :
    gapLe a b c₁ c₂ ↔
      gapCellEquivStepPoset ha hb hcop c₁ ≤ gapCellEquivStepPoset ha hb hcop c₂ := by
  rw [gapLe_iff, YoungDiagram.stepPoset_le_iff, gapCellEquivStepPoset_apply,
    gapCellEquivStepPoset_apply]

/-- Product-order characterization: `c₁ ⪯ c₂` in the gap poset if and only if `c₂ ≤ c₁` in
`ℕ × ℕ` coordinates (so `c₂` is weakly southwest of `c₁`). -/
theorem gapLe_iff_prod_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (c₁ c₂ : ↥(gapDiagram a b)) :
    gapLe a b c₁ c₂ ↔ c₂.1.1 ≤ c₁.1.1 ∧ c₂.1.2 ≤ c₁.1.2 := by
  have h1 := intCast_cellGapValue (mem_gapDiagram_iff.mp c₁.2)
  have h2 := intCast_cellGapValue (mem_gapDiagram_iff.mp c₂.2)
  constructor
  · rintro ⟨hle, hcl⟩
    rw [AddSubmonoid.mem_closure_pair] at hcl
    rcases hcl with ⟨u, v, huv⟩
    simp only [smul_eq_mul] at huv
    have hdiffZ : ((c₁.1.2 : ℤ) - c₂.1.2) * a + ((c₁.1.1 : ℤ) - c₂.1.1) * b =
        (u : ℤ) * a + (v : ℤ) * b := by
      have hcast : ((cellGapValue a b c₂.1 - cellGapValue a b c₁.1 : ℕ) : ℤ) =
          (u : ℤ) * a + v * b := by exact_mod_cast huv.symm
      rw [Nat.cast_sub hle, h1, h2] at hcast
      simp only [gridGapValue_def, cellToGrid_def] at hcast
      linarith
    have hrel : ((c₁.1.2 : ℤ) - c₂.1.2 - u) * a = ((c₂.1.1 : ℤ) - c₁.1.1 + v) * b := by
      linarith
    have hiscop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd : (b : ℤ) ∣ (a : ℤ) * ((c₁.1.2 : ℤ) - c₂.1.2 - u) :=
      ⟨(c₂.1.1 : ℤ) - c₁.1.1 + v, by linarith⟩
    obtain ⟨k, hk⟩ := hiscop.symm.dvd_of_dvd_mul_left hdvd
    have hc1_lt := fst_lt_and_snd_lt_of_gridGapValue_pos (mem_gapDiagram_iff.mp c₁.2)
    have hc2_lt := fst_lt_and_snd_lt_of_gridGapValue_pos (mem_gapDiagram_iff.mp c₂.2)
    have hk0 : k = 0 := by
      by_contra hne
      rcases Int.lt_or_gt_of_ne hne with hk_neg | hk_pos
      · have hle_neg : k ≤ -1 := by omega
        have hk' : (c₂.1.1 : ℤ) - c₁.1.1 + v = k * a := by
          apply mul_left_cancel₀ (by omega : (b : ℤ) ≠ 0)
          calc (b : ℤ) * ((c₂.1.1 : ℤ) - c₁.1.1 + v)
              = ((c₁.1.2 : ℤ) - c₂.1.2 - u) * a := by rw [mul_comm, hrel]
            _ = (b : ℤ) * (k * a) := by rw [hk]; ring
        have ha_le : (a : ℤ) ≤ (c₁.1.1 : ℤ) - c₂.1.1 - v := by nlinarith
        omega
      · have hge_one : 1 ≤ k := by omega
        have hb_le : (b : ℤ) ≤ (c₁.1.2 : ℤ) - c₂.1.2 - u := by nlinarith
        omega
    rw [hk0, mul_zero] at hk
    have h0 : (b : ℤ) * ((c₂.1.1 : ℤ) - c₁.1.1 + v) = 0 := by
      calc (b : ℤ) * ((c₂.1.1 : ℤ) - c₁.1.1 + v)
          = ((c₁.1.2 : ℤ) - c₂.1.2 - u) * a := by rw [mul_comm, hrel]
        _ = 0 := by rw [hk, zero_mul]
    rcases mul_eq_zero.mp h0 with hb0 | hy0 <;> omega
  · rintro ⟨hr, hc⟩
    set u := c₁.1.2 - c₂.1.2
    set v := c₁.1.1 - c₂.1.1
    have hdiff : (cellGapValue a b c₂.1 : ℤ) - cellGapValue a b c₁.1 =
        (u : ℤ) * a + (v : ℤ) * b := by
      rw [h1, h2]; simp only [gridGapValue_def, cellToGrid_def, u, v, Nat.cast_sub hc,
        Nat.cast_sub hr]; ring
    have hle : cellGapValue a b c₁.1 ≤ cellGapValue a b c₂.1 := by
      have : (0 : ℤ) ≤ (u : ℤ) * a + v * b := by positivity
      omega
    refine ⟨hle, ?_⟩
    rw [AddSubmonoid.mem_closure_pair]
    refine ⟨u, v, ?_⟩
    simp only [smul_eq_mul]; zify [hle]; linarith

/-- `(0, 0)` is the unique maximum element of `(gapDiagram a b, gapLe)`. -/
theorem gapLe_gapMaxCell {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b)
    (c : ↥(gapDiagram a b)) :
    gapLe a b c (gapMaxCell a b ha hab) :=
  (gapLe_iff_prod_le (by omega) (by omega) hcop c (gapMaxCell a b ha hab)).mpr
    ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Order isomorphism between `↥(gapDiagram a b)` (ordered coordinatewise on `ℕ × ℕ`) and
`(YoungDiagram.StepPoset {a, b})ᵒᵈ`. -/
noncomputable def gapPosetOrderIso {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    ↥(gapDiagram a b) ≃o (YoungDiagram.StepPoset ({a, b} : Set ℕ))ᵒᵈ where
  toEquiv := (gapCellEquivStepPoset ha hb hcop).trans OrderDual.toDual
  map_rel_iff' {c₁ c₂} := by
    change OrderDual.toDual (gapCellEquivStepPoset ha hb hcop c₁) ≤
      OrderDual.toDual (gapCellEquivStepPoset ha hb hcop c₂) ↔ c₁ ≤ c₂
    rw [OrderDual.toDual_le_toDual, ← gapLe_iff_stepPoset_le ha hb hcop,
      gapLe_iff_prod_le ha hb hcop]
    exact Iff.rfl

/-- Canonical bijection between subdiagrams `D ≤ gapDiagram a b` and upward-closed subsets of
`YoungDiagram.StepPoset {a, b}`. -/
noncomputable def subdiagramEquivUpperSet {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    {D : YoungDiagram // D ≤ gapDiagram a b} ≃
      UpperSet (YoungDiagram.StepPoset ({a, b} : Set ℕ)) where
  toFun D :=
    ⟨{x : YoungDiagram.StepPoset ({a, b} : Set ℕ) |
        ((gapCellEquivStepPoset ha hb hcop).symm x).1 ∈ D.1},
      fun x y hxy hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        let cx := (gapCellEquivStepPoset ha hb hcop).symm x
        let cy := (gapCellEquivStepPoset ha hb hcop).symm y
        have hgap : gapLe a b cx cy := by
          rw [gapLe_iff_stepPoset_le ha hb hcop]; simpa [cx, cy] using hxy
        have hprod := (gapLe_iff_prod_le ha hb hcop cx cy).mp hgap
        exact D.1.up_left_mem hprod.1 hprod.2 hx⟩
  invFun U :=
    ⟨{ cells := by
          classical
          exact (gapDiagram a b).cells.filter
            (fun c ↦ ∃ h : c ∈ gapDiagram a b, gapCellEquivStepPoset ha hb hcop ⟨c, h⟩ ∈ U)
       isLowerSet := by
          classical
          intro c₁ c₂ hle hc₁
          simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc₁ ⊢
          have hc₂_mem : c₂ ∈ gapDiagram a b := (gapDiagram a b).isLowerSet hle hc₁.1
          refine ⟨hc₂_mem, hc₂_mem, ?_⟩
          rcases hc₁.2 with ⟨hc₁_mem, hU⟩
          have hgap : gapLe a b ⟨c₁, hc₁_mem⟩ ⟨c₂, hc₂_mem⟩ :=
            (gapLe_iff_prod_le ha hb hcop ⟨c₁, hc₁_mem⟩ ⟨c₂, hc₂_mem⟩).mpr ⟨hle.1, hle.2⟩
          exact U.upper ((gapLe_iff_stepPoset_le ha hb hcop _ _).mp hgap) hU },
      fun c hc ↦ by
        classical
        change c ∈ (gapDiagram a b).cells.filter _ at hc
        exact (Finset.mem_filter.mp hc).1⟩
  left_inv D := by
    classical
    ext c
    simp only [YoungDiagram.mem_cells, Finset.mem_filter]
    constructor
    · rintro ⟨hcG, hmem, hcU⟩
      change ((gapCellEquivStepPoset ha hb hcop).symm
        (gapCellEquivStepPoset ha hb hcop ⟨c, hmem⟩)).1 ∈ D.1 at hcU
      rwa [Equiv.symm_apply_apply] at hcU
    · intro hc
      refine ⟨D.2 hc, D.2 hc, ?_⟩
      change ((gapCellEquivStepPoset ha hb hcop).symm
        (gapCellEquivStepPoset ha hb hcop ⟨c, D.2 hc⟩)).1 ∈ D.1
      rwa [Equiv.symm_apply_apply]
  right_inv U := by
    classical
    ext x
    simp only [SetLike.mem_coe, UpperSet.mem_mk, Set.mem_ofPred_eq, YoungDiagram.mem_cells,
      YoungDiagram.mem_mk, Finset.mem_filter, Subtype.coe_eta, Equiv.apply_symm_apply]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx,
      fun hx ↦ ⟨((gapCellEquivStepPoset ha hb hcop).symm x).2,
        ((gapCellEquivStepPoset ha hb hcop).symm x).2, hx⟩⟩

/-- Membership characterization for `Papers.arxiv_2604_13238.subdiagramEquivUpperSet`. -/
@[simp, grind =]
theorem mem_subdiagramEquivUpperSet_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (D : {D : YoungDiagram // D ≤ gapDiagram a b})
    (c : ↥(gapDiagram a b)) :
    gapCellEquivStepPoset ha hb hcop c ∈ subdiagramEquivUpperSet ha hb hcop D ↔ c.1 ∈ D.1 := by
  change ((gapCellEquivStepPoset ha hb hcop).symm
    (gapCellEquivStepPoset ha hb hcop c)).1 ∈ D.1 ↔ c.1 ∈ D.1
  rw [Equiv.symm_apply_apply]

/-! ### Grid arrows and row projections / antiprojections (Section 2) -/

/-- Arrow relation $i \to j \iff 0 \le g(j) - g(i) < a$ on $\mathbb{Z}^2$. -/
def gridArrow (a b : ℕ) (i j : ℤ × ℤ) : Prop :=
  0 ≤ gridGapValue a b j - gridGapValue a b i ∧ gridGapValue a b j - gridGapValue a b i < a

/-- Decidability of `Papers.arxiv_2604_13238.gridArrow`. -/
instance decidableGridArrow (a b : ℕ) (i j : ℤ × ℤ) : Decidable (gridArrow a b i j) :=
  inferInstanceAs (Decidable (0 ≤ gridGapValue a b j - gridGapValue a b i ∧
    gridGapValue a b j - gridGapValue a b i < a))

/-- Definitional unfolding of `Papers.arxiv_2604_13238.gridArrow`. -/
theorem gridArrow_def (a b : ℕ) (i j : ℤ × ℤ) :
    gridArrow a b i j ↔
      0 ≤ gridGapValue a b j - gridGapValue a b i ∧
        gridGapValue a b j - gridGapValue a b i < a := Iff.rfl

/-- Characterization of `Papers.arxiv_2604_13238.gridArrow`. -/
@[simp, grind =]
theorem gridArrow_iff (a b : ℕ) (i j : ℤ × ℤ) :
    gridArrow a b i j ↔
      0 ≤ gridGapValue a b j - gridGapValue a b i ∧
        gridGapValue a b j - gridGapValue a b i < a := Iff.rfl

/-- Self-loop reflexivity of `gridArrow` when `0 < a`. -/
theorem gridArrow_refl {a b : ℕ} (ha : 0 < a) (i : ℤ × ℤ) : gridArrow a b i i := by
  simp [gridArrow_def, ha]

/-- Translation invariance of `gridArrow` under shifting both endpoints by `d`. -/
theorem gridArrow_add_shift (a b : ℕ) (i j d : ℤ × ℤ) :
    gridArrow a b (i + d) (j + d) ↔ gridArrow a b i j := by
  simp only [gridArrow_def, gridGapValue_sub_add_shift]

/-- **Orientation dichotomy**: for `0 < a < b`, every arrow `gridArrow a b i j` is
either a self-loop `i = j`, strictly southeast (`i.1 < j.1 ∧ j.2 < i.2`), or strictly northwest
(`j.1 < i.1 ∧ i.2 < j.2`). -/
theorem gridArrow_orientation {a b : ℕ} (ha : 0 < a) (hab : a < b) {i j : ℤ × ℤ}
    (hij : gridArrow a b i j) :
    i = j ∨ (i.1 < j.1 ∧ j.2 < i.2) ∨ (j.1 < i.1 ∧ i.2 < j.2) := by
  have hdiff : gridGapValue a b j - gridGapValue a b i =
      (a : ℤ) * (i.1 - j.1) + b * (i.2 - j.2) := by
    simp only [gridGapValue_def]; ring
  rw [gridArrow_def, hdiff] at hij
  rcases lt_trichotomy i.1 j.1 with hx_lt | hx_eq | hx_gt <;>
    rcases lt_trichotomy i.2 j.2 with hy_lt | hy_eq | hy_gt
  · exfalso; nlinarith
  · exfalso; have : i.2 - j.2 = 0 := by omega
    rw [this, mul_zero, add_zero] at hij; nlinarith
  · exact Or.inr (Or.inl ⟨hx_lt, hy_gt⟩)
  · exfalso; have : i.1 - j.1 = 0 := by omega
    rw [this, mul_zero, zero_add] at hij; nlinarith
  · exact Or.inl (Prod.ext hx_eq hy_eq)
  · exfalso; have : i.1 - j.1 = 0 := by omega
    rw [this, mul_zero, zero_add] at hij; nlinarith
  · exact Or.inr (Or.inr ⟨hx_gt, hy_lt⟩)
  · exfalso; have : i.2 - j.2 = 0 := by omega
    rw [this, mul_zero, add_zero] at hij; nlinarith
  · exfalso; nlinarith

/-- Equal rows force an arrow to be a self-loop. -/
theorem gridArrow_eq_of_snd_eq {a b : ℕ} (ha : 0 < a) (hab : a < b) {i j : ℤ × ℤ}
    (hij : gridArrow a b i j) (hsnd : i.2 = j.2) : i = j := by
  rcases gridArrow_orientation ha hab hij with rfl | ⟨_, h⟩ | ⟨_, h⟩
  · rfl
  all_goals omega

/-- Unique projection $\mathrm{proj}_r(i)$ of `i` onto row `y = r`. -/
def projRow (a b : ℕ) (r : ℤ) (i : ℤ × ℤ) : ℤ × ℤ :=
  (((a : ℤ) * b - b * r - gridGapValue a b i) / (a : ℤ), r)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.projRow`. -/
theorem projRow_def (a b : ℕ) (r : ℤ) (i : ℤ × ℤ) :
    projRow a b r i = (((a : ℤ) * b - b * r - gridGapValue a b i) / (a : ℤ), r) := rfl

/-- Row coordinate of `Papers.arxiv_2604_13238.projRow`. -/
@[simp, grind =]
theorem projRow_snd (a b : ℕ) (r : ℤ) (i : ℤ × ℤ) : (projRow a b r i).2 = r := rfl

/-- Unique antiprojection $\mathrm{antiproj}_r(i)$ of `i` onto row `y = r`. -/
def antiprojRow (a b : ℕ) (r : ℤ) (i : ℤ × ℤ) : ℤ × ℤ :=
  (((a : ℤ) * b - b * r - gridGapValue a b i + a - 1) / (a : ℤ), r)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.antiprojRow`. -/
theorem antiprojRow_def (a b : ℕ) (r : ℤ) (i : ℤ × ℤ) :
    antiprojRow a b r i = (((a : ℤ) * b - b * r - gridGapValue a b i + a - 1) / (a : ℤ), r) := rfl

/-- Row coordinate of `Papers.arxiv_2604_13238.antiprojRow`. -/
@[simp, grind =]
theorem antiprojRow_snd (a b : ℕ) (r : ℤ) (i : ℤ × ℤ) : (antiprojRow a b r i).2 = r := rfl

/-- `i → projRow a b r i` holds whenever `0 < a`. -/
theorem gridArrow_projRow {a b : ℕ} (ha : 0 < a) (r : ℤ) (i : ℤ × ℤ) :
    gridArrow a b i (projRow a b r i) := by
  rw [gridArrow_def, projRow_def, gridGapValue_apply]
  set N : ℤ := (a : ℤ) * b - b * r - gridGapValue a b i
  have haZ : (0 : ℤ) < a := by omega
  have hdiv := Int.mul_ediv_add_emod N a
  have hmod_nn : 0 ≤ N % (a : ℤ) := Int.emod_nonneg N haZ.ne'
  have hmod_lt : N % (a : ℤ) < a := Int.emod_lt_of_pos N haZ
  have hgap : (a : ℤ) * b - a * (N / a) - b * r - gridGapValue a b i = N % a := by linarith
  rw [hgap]
  exact ⟨hmod_nn, hmod_lt⟩

/-- `antiprojRow a b r i → i` holds whenever `0 < a`. -/
theorem gridArrow_antiprojRow {a b : ℕ} (ha : 0 < a) (r : ℤ) (i : ℤ × ℤ) :
    gridArrow a b (antiprojRow a b r i) i := by
  rw [gridArrow_def, antiprojRow_def]
  set N : ℤ := (a : ℤ) * b - b * r - gridGapValue a b i
  set M : ℤ := N + a - 1
  have haZ : (0 : ℤ) < a := by omega
  have hdiv := Int.mul_ediv_add_emod M a
  have hmod_nn : 0 ≤ M % (a : ℤ) := Int.emod_nonneg M haZ.ne'
  have hmod_lt : M % (a : ℤ) < a := Int.emod_lt_of_pos M haZ
  have hgv : gridGapValue a b (M / (a : ℤ), r) = (a : ℤ) * b - a * (M / a) - b * r := rfl
  have hgap : gridGapValue a b i - gridGapValue a b (M / (a : ℤ), r) =
      (a : ℤ) - 1 - M % a := by linarith
  rw [hgap]; omega

/-- Characterization of row projections: in row `r`, `p` receives an arrow from `i` iff
`p = projRow a b r i`. -/
theorem eq_projRow_iff {a b : ℕ} (ha : 0 < a) (r : ℤ) (i p : ℤ × ℤ) :
    p.2 = r ∧ gridArrow a b i p ↔ p = projRow a b r i := by
  constructor
  · rintro ⟨hr, hij⟩
    have hproj := gridArrow_projRow ha (b := b) r i
    rw [gridArrow_def, gridGapValue_def] at hij hproj
    have hproj_snd : (projRow a b r i).2 = r := projRow_snd a b r i
    have hbound1 : -((a : ℤ)) < (a : ℤ) * ((projRow a b r i).1 - p.1) := by
      simp only [gridGapValue_def, hr, hproj_snd] at hij hproj; nlinarith
    have hbound2 : (a : ℤ) * ((projRow a b r i).1 - p.1) < (a : ℤ) := by
      simp only [gridGapValue_def, hr, hproj_snd] at hij hproj; nlinarith
    have hx_eq : p.1 = (projRow a b r i).1 := by
      by_contra hne
      rcases Int.lt_or_gt_of_ne hne with hlt | hgt
      · have : 1 ≤ (projRow a b r i).1 - p.1 := by omega
        nlinarith
      · have : (projRow a b r i).1 - p.1 ≤ -1 := by omega
        nlinarith
    exact Prod.ext hx_eq (hr.trans hproj_snd.symm)
  · rintro rfl
    exact ⟨projRow_snd a b r i, gridArrow_projRow ha r i⟩

/-- Characterization of row antiprojections: in row `r`, `k` sends an arrow to `i` iff
`k = antiprojRow a b r i`. -/
theorem eq_antiprojRow_iff {a b : ℕ} (ha : 0 < a) (r : ℤ) (i k : ℤ × ℤ) :
    k.2 = r ∧ gridArrow a b k i ↔ k = antiprojRow a b r i := by
  constructor
  · rintro ⟨hr, hki⟩
    have hanti := gridArrow_antiprojRow ha (b := b) r i
    rw [gridArrow_def] at hki hanti
    have hsnd : (antiprojRow a b r i).2 = r := antiprojRow_snd a b r i
    have hbound1 : -((a : ℤ)) < (a : ℤ) * (k.1 - (antiprojRow a b r i).1) := by
      simp only [gridGapValue_def, hr, hsnd] at hki hanti; nlinarith
    have hbound2 : (a : ℤ) * (k.1 - (antiprojRow a b r i).1) < (a : ℤ) := by
      simp only [gridGapValue_def, hr, hsnd] at hki hanti; nlinarith
    have hx_eq : k.1 = (antiprojRow a b r i).1 := by
      by_contra hne
      rcases Int.lt_or_gt_of_ne hne with hlt | hgt
      · have : k.1 - (antiprojRow a b r i).1 ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k.1 - (antiprojRow a b r i).1 := by omega
        nlinarith
    exact Prod.ext hx_eq (hr.trans hsnd.symm)
  · rintro rfl
    exact ⟨antiprojRow_snd a b r i, gridArrow_antiprojRow ha r i⟩

/-- Unique existence of the projection of `i` onto row `r`. -/
theorem existsUnique_gridArrow_row {a b : ℕ} (ha : 0 < a) (r : ℤ) (i : ℤ × ℤ) :
    ∃! j : ℤ × ℤ, j.2 = r ∧ gridArrow a b i j :=
  ⟨projRow a b r i, ⟨projRow_snd a b r i, gridArrow_projRow ha r i⟩,
    fun j hj ↦ (eq_projRow_iff ha r i j).mp hj⟩

/-- Unique existence of the antiprojection of `i` onto row `r`. -/
theorem existsUnique_row_gridArrow {a b : ℕ} (ha : 0 < a) (r : ℤ) (i : ℤ × ℤ) :
    ∃! k : ℤ × ℤ, k.2 = r ∧ gridArrow a b k i :=
  ⟨antiprojRow a b r i, ⟨antiprojRow_snd a b r i, gridArrow_antiprojRow ha r i⟩,
    fun k hk ↦ (eq_antiprojRow_iff ha r i k).mp hk⟩

/-- Extremal characterization of `projRow`: it is the lowest-valued cell in row `r` with value
at least `g(i)`. -/
theorem projRow_least_val {a b : ℕ} (ha : 0 < a) (r : ℤ) (i : ℤ × ℤ) :
    gridGapValue a b i ≤ gridGapValue a b (projRow a b r i) ∧
      ∀ q : ℤ × ℤ, q.2 = r → gridGapValue a b i ≤ gridGapValue a b q →
        gridGapValue a b (projRow a b r i) ≤ gridGapValue a b q := by
  have hproj := gridArrow_projRow ha (b := b) r i
  rw [gridArrow_def] at hproj
  refine ⟨by omega, fun q hqr hq ↦ ?_⟩
  by_contra hlt
  have hsub : gridGapValue a b (projRow a b r i) - gridGapValue a b q =
      (a : ℤ) * (q.1 - (projRow a b r i).1) := by
    simp only [gridGapValue_def, hqr, projRow_snd]; ring
  have hge1 : 1 ≤ q.1 - (projRow a b r i).1 := by
    by_contra hle
    have : q.1 - (projRow a b r i).1 ≤ 0 := by omega
    nlinarith
  nlinarith

/-- Extremal characterization of `antiprojRow`: it is the highest-valued cell in row `r` with
value at most `g(i)`. -/
theorem antiprojRow_greatest_val {a b : ℕ} (ha : 0 < a) (r : ℤ) (i : ℤ × ℤ) :
    gridGapValue a b (antiprojRow a b r i) ≤ gridGapValue a b i ∧
      ∀ q : ℤ × ℤ, q.2 = r → gridGapValue a b q ≤ gridGapValue a b i →
        gridGapValue a b q ≤ gridGapValue a b (antiprojRow a b r i) := by
  have hanti := gridArrow_antiprojRow ha (b := b) r i
  rw [gridArrow_def] at hanti
  refine ⟨by omega, fun q hqr hq ↦ ?_⟩
  by_contra hlt
  have hsub : gridGapValue a b q - gridGapValue a b (antiprojRow a b r i) =
      (a : ℤ) * ((antiprojRow a b r i).1 - q.1) := by
    simp only [gridGapValue_def, hqr, antiprojRow_snd]; ring
  have hge1 : 1 ≤ (antiprojRow a b r i).1 - q.1 := by
    by_contra hle
    have : (antiprojRow a b r i).1 - q.1 ≤ 0 := by omega
    nlinarith
  nlinarith

/-- For `c ∈ gridGapSet a b` and `1 ≤ r ≤ c.2`, the projection `projRow a b r c` remains in
`gridGapSet a b`. -/
theorem projRow_mem_gridGapSet_of_le {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {c : ℤ × ℤ} (hc : c ∈ gridGapSet a b) {r : ℤ} (hr1 : 1 ≤ r) (hrc : r ≤ c.2) :
    projRow a b r c ∈ gridGapSet a b := by
  have hmem := (mem_gridGapSet_iff a b).mp hc
  have harr := gridArrow_projRow ha (b := b) r c
  have hx1 : 1 ≤ (projRow a b r c).1 := by
    rcases gridArrow_orientation ha hab harr with heq | hse | hnw
    · rw [← heq]; exact hmem.1
    · exact le_trans hmem.1 hse.1.le
    · exfalso; have hsnd : (projRow a b r c).2 = r := projRow_snd a b r c; omega
  have hgpos : 0 < gridGapValue a b (projRow a b r c) :=
    lt_of_lt_of_le hmem.2.2 (projRow_least_val ha r c).1
  exact (mem_gridGapSet_iff a b).mpr ⟨hx1, by simp [hr1], hgpos⟩

/-- Concrete row-projection witness at `(a, b) = (4, 5)` including an exterior grid target. -/
theorem figure1_projections_four_five :
    projRow 4 5 2 (1, 3) = (2, 2) ∧
      projRow 4 5 1 (1, 3) = (3, 1) ∧
      projRow 4 5 2 (3, 1) = (1, 2) ∧
      projRow 4 5 2 (2, 1) = (0, 2) ∧
      (0, 2) ∉ gridGapSet 4 5 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  simp [gridGapSet_def]

/-! ### Kernel weight, quadratic form, bilinear forms, indicators, and decreasing cone -/

/-- Kernel weight $K(d) = \mathbf{1}_{d \ge 0} - \mathbf{1}_{d \ge a} - \mathbf{1}_{d \ge b} +
\mathbf{1}_{d \ge a + b}$. -/
def kernelWeight (a b : ℕ) (d : ℤ) : ℤ :=
  (if 0 ≤ d then 1 else 0) - (if (a : ℤ) ≤ d then 1 else 0) -
    (if (b : ℤ) ≤ d then 1 else 0) + (if (a : ℤ) + b ≤ d then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.kernelWeight`. -/
theorem kernelWeight_def (a b : ℕ) (d : ℤ) :
    kernelWeight a b d =
      (if 0 ≤ d then 1 else 0) - (if (a : ℤ) ≤ d then 1 else 0) -
        (if (b : ℤ) ≤ d then 1 else 0) + (if (a : ℤ) + b ≤ d then 1 else 0) := rfl

/-- Reformulation of `kernelWeight` as
$\mathbf{1}_{0 \le d < a} - \mathbf{1}_{b \le d < a + b}$. -/
theorem kernelWeight_eq_interval_sub (a b : ℕ) (d : ℤ) :
    kernelWeight a b d =
      (if 0 ≤ d ∧ d < (a : ℤ) then 1 else 0) -
        (if (b : ℤ) ≤ d ∧ d < (a : ℤ) + b then 1 else 0) := by
  rw [kernelWeight_def]; split_ifs <;> omega

/-- Difference of cell gap values equals arrow vs north-shifted-target arrow indicator. -/
theorem kernelWeight_cell_eq_arrow_sub (a b : ℕ) (i j : ↥(gapDiagram a b)) :
    kernelWeight a b
        (gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1)) =
      (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1) then 1 else 0) -
        (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1 + (0, 1)) then 1 else 0) := by
  rw [kernelWeight_eq_interval_sub]
  have hshift : gridGapValue a b (cellToGrid j.1 + (0, 1)) =
      gridGapValue a b (cellToGrid j.1) - b := by
    simp only [gridGapValue_def, Prod.fst_add, Prod.snd_add, add_zero]; ring
  have h1 : gridArrow a b (cellToGrid i.1) (cellToGrid j.1) ↔
      0 ≤ gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1) ∧
        gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1) < (a : ℤ) :=
    Iff.rfl
  have h2 : gridArrow a b (cellToGrid i.1) (cellToGrid j.1 + (0, 1)) ↔
      (b : ℤ) ≤ gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1) ∧
        gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1) < (a : ℤ) + b := by
    rw [gridArrow_def, hshift]; omega
  rw [ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext h2) (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- Non-symmetrized raw bilinear form
$B'(\mathbf{n}, \mathbf{n}') = \sum_{i, j \in G} K(g(j) - g(i)) n_i n'_j$ on $\mathbb{R}^G$. -/
noncomputable def gapRawBilin (a b : ℕ) :
    LinearMap.BilinForm ℝ (↥(gapDiagram a b) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun n n' ↦ ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
      (kernelWeight a b
        (gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1)) : ℝ) *
        n i * n' j)
    (fun n₁ n₂ n' ↦ by
      simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun c n n' ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun n n'₁ n'₂ ↦ by
      simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun c n n' ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Evaluation formula for `Papers.arxiv_2604_13238.gapRawBilin`. -/
@[simp, grind =]
theorem gapRawBilin_apply (a b : ℕ) (n n' : ↥(gapDiagram a b) → ℝ) :
    gapRawBilin a b n n' =
      ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
        (kernelWeight a b
          (gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1)) : ℝ) *
          n i * n' j := rfl

/-- Quadratic form $Q(\mathbf{n}) = B'(\mathbf{n}, \mathbf{n})$ on $\mathbb{R}^G$. -/
noncomputable def gapQuadForm (a b : ℕ) :
    QuadraticForm ℝ (↥(gapDiagram a b) → ℝ) :=
  (gapRawBilin a b).toQuadraticMap

/-- Definitional unfolding of `Papers.arxiv_2604_13238.gapQuadForm`. -/
theorem gapQuadForm_def (a b : ℕ) :
    gapQuadForm a b = (gapRawBilin a b).toQuadraticMap := rfl

/-- Kernel-weight evaluation formula for `Papers.arxiv_2604_13238.gapQuadForm`. -/
@[simp, grind =]
theorem gapQuadForm_apply (a b : ℕ) (n : ↥(gapDiagram a b) → ℝ) :
    gapQuadForm a b n =
      ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
        (kernelWeight a b
          (gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1)) : ℝ) *
          n i * n j := rfl

/-- Arrow-indicator summation reformulation of `Papers.arxiv_2604_13238.gapQuadForm`. -/
theorem gapQuadForm_eq_sum_arrow (a b : ℕ) (n : ↥(gapDiagram a b) → ℝ) :
    gapQuadForm a b n =
      ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
        (((if gridArrow a b (cellToGrid i.1) (cellToGrid j.1) then (1 : ℝ) else 0) -
          (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1 + (0, 1)) then 1 else 0)) *
          n i * n j) := by
  rw [gapQuadForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hk : (kernelWeight a b
      (gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1)) : ℝ) =
      (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1) then 1 else 0) -
        (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1 + (0, 1)) then 1 else 0) := by
    exact_mod_cast kernelWeight_cell_eq_arrow_sub a b i j
  rw [hk]

/-- General uniqueness of the symmetric bilinear form associated with a real quadratic form. -/
theorem eq_associated_of_isSymm_of_diag_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm)
    (hDiag : ∀ v : V, B v v = Q v) :
    B = QuadraticMap.associated (R := ℝ) Q := by
  ext u v
  rw [QuadraticMap.associated_apply]
  have hsum := hDiag (u + v)
  have hu := hDiag u
  have hv := hDiag v
  have hsym : B v u = B u v := by simpa using hSymm.eq v u
  have hexp : B (u + v) (u + v) = B u u + B u v + B v u + B v v := by
    simp only [map_add, LinearMap.add_apply]; ring
  rw [hexp, hsym, hu, hv] at hsum
  simp only [Module.End.smul_def]
  change B u v = (2 : ℝ)⁻¹ * (Q (u + v) - Q u - Q v)
  linarith

/-- The unique symmetric bilinear form $B(\mathbf{n}, \mathbf{n}')$ associated with
$Q = \mathrm{gapQuadForm}\; a\; b$. -/
noncomputable def gapBilinForm (a b : ℕ) :
    LinearMap.BilinForm ℝ (↥(gapDiagram a b) → ℝ) :=
  QuadraticMap.associated (R := ℝ) (gapQuadForm a b)

/-- Symmetry of `Papers.arxiv_2604_13238.gapBilinForm`. -/
theorem gapBilinForm_isSymm (a b : ℕ) : (gapBilinForm a b).IsSymm :=
  QuadraticForm.associated_isSymm ℝ (gapQuadForm a b)

/-- Diagonal identity `gapBilinForm a b n n = gapQuadForm a b n`. -/
@[simp, grind =]
theorem gapBilinForm_self (a b : ℕ) (n : ↥(gapDiagram a b) → ℝ) :
    gapBilinForm a b n n = gapQuadForm a b n :=
  QuadraticMap.associated_eq_self_apply ℝ (gapQuadForm a b) n

/-- Polarization formula for `Papers.arxiv_2604_13238.gapBilinForm`. -/
theorem gapBilinForm_apply_eq_polar (a b : ℕ) (n n' : ↥(gapDiagram a b) → ℝ) :
    gapBilinForm a b n n' =
      (1 / 2 : ℝ) * (gapQuadForm a b (n + n') - gapQuadForm a b n - gapQuadForm a b n') := by
  rw [gapBilinForm, QuadraticMap.associated_apply]
  change (2 : ℝ)⁻¹ * (gapQuadForm a b (n + n') - gapQuadForm a b n - gapQuadForm a b n') = _
  ring

/-- Symmetrization formula `B(n, n') = (1 / 2) * (B'(n, n') + B'(n', n))`. -/
theorem gapBilinForm_apply_eq_symmetrize (a b : ℕ) (n n' : ↥(gapDiagram a b) → ℝ) :
    gapBilinForm a b n n' =
      (1 / 2 : ℝ) * (gapRawBilin a b n n' + gapRawBilin a b n' n) := by
  rw [gapBilinForm, gapQuadForm_def, QuadraticMap.associated_toQuadraticMap]
  change (2 : ℝ)⁻¹ * (gapRawBilin a b n n' + gapRawBilin a b n' n) = _
  ring

/-- Indicator vector $\mathbf{1}_D \in \mathbb{R}^G$ of a Young diagram $D$. -/
def gapIndicator (a b : ℕ) (D : YoungDiagram) : ↥(gapDiagram a b) → ℝ :=
  fun c ↦ if c.1 ∈ D then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2604_13238.gapIndicator`. -/
theorem gapIndicator_def (a b : ℕ) (D : YoungDiagram) :
    gapIndicator a b D = fun c : ↥(gapDiagram a b) ↦ if c.1 ∈ D then 1 else 0 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2604_13238.gapIndicator`. -/
@[simp, grind =]
theorem gapIndicator_apply (a b : ℕ) (D : YoungDiagram) (c : ↥(gapDiagram a b)) :
    gapIndicator a b D c = if c.1 ∈ D then 1 else 0 := rfl

/-- Indicator of the empty Young diagram vanishes identically. -/
@[simp, grind =]
theorem gapIndicator_bot (a b : ℕ) : gapIndicator a b ⊥ = 0 := by ext c; simp

/-- Positivity cone $C_{\mathbb{R}} = \{\mathbf{n} \in \mathbb{R}^G : n_i \ge 0,\;
n_j \ge n_i \text{ if } j - i \in \langle a, b \rangle\}$. -/
def decreasingCone (a b : ℕ) : Set (↥(gapDiagram a b) → ℝ) :=
  {n | (∀ i, 0 ≤ n i) ∧ ∀ i j, gapLe a b i j → n i ≤ n j}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.decreasingCone`. -/
theorem decreasingCone_def (a b : ℕ) :
    decreasingCone a b =
      {n : ↥(gapDiagram a b) → ℝ | (∀ i, 0 ≤ n i) ∧ ∀ i j, gapLe a b i j → n i ≤ n j} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.decreasingCone`. -/
@[simp, grind =]
theorem mem_decreasingCone_iff (a b : ℕ) {n : ↥(gapDiagram a b) → ℝ} :
    n ∈ decreasingCone a b ↔ (∀ i, 0 ≤ n i) ∧ ∀ i j, gapLe a b i j → n i ≤ n j := Iff.rfl

/-- For positive coprime `(a, b)`, `decreasingCone a b` consists of nonnegative antitone
functions on `↥(gapDiagram a b)`. -/
theorem mem_decreasingCone_iff_antitone {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    {n : ↥(gapDiagram a b) → ℝ} :
    n ∈ decreasingCone a b ↔ (∀ i, 0 ≤ n i) ∧ Antitone n := by
  rw [mem_decreasingCone_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h i j hgap ↦ ?_⟩
  · exact h j i ((gapLe_iff_prod_le ha hb hcop j i).mpr hij)
  · exact h ((gapLe_iff_prod_le ha hb hcop i j).mp hgap)

/-- Zero vector belongs to `decreasingCone a b`. -/
theorem zero_mem_decreasingCone (a b : ℕ) : (0 : ↥(gapDiagram a b) → ℝ) ∈ decreasingCone a b :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩

/-- Addition closure of `decreasingCone a b`. -/
theorem add_mem_decreasingCone {a b : ℕ} {n n' : ↥(gapDiagram a b) → ℝ}
    (hn : n ∈ decreasingCone a b) (hn' : n' ∈ decreasingCone a b) :
    n + n' ∈ decreasingCone a b :=
  ⟨fun i ↦ add_nonneg (hn.1 i) (hn'.1 i), fun i j hij ↦ add_le_add (hn.2 i j hij) (hn'.2 i j hij)⟩

/-- Nonnegative scalar multiplication closure of `decreasingCone a b`. -/
theorem smul_mem_decreasingCone {a b : ℕ} {c : ℝ} (hc : 0 ≤ c) {n : ↥(gapDiagram a b) → ℝ}
    (hn : n ∈ decreasingCone a b) :
    c • n ∈ decreasingCone a b :=
  ⟨fun i ↦ mul_nonneg hc (hn.1 i), fun i j hij ↦ mul_le_mul_of_nonneg_left (hn.2 i j hij) hc⟩

/-- Indicator vector of any Young diagram belongs to `decreasingCone a b` for positive coprime
`(a, b)`. -/
theorem gapIndicator_mem_decreasingCone {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (D : YoungDiagram) :
    gapIndicator a b D ∈ decreasingCone a b := by
  rw [mem_decreasingCone_iff_antitone ha hb hcop]
  refine ⟨fun i ↦ by by_cases hi : i.1 ∈ D <;> simp [hi], fun i j hij ↦ ?_⟩
  simp only [gapIndicator_apply]
  by_cases hj : j.1 ∈ D
  · simp [hj, D.up_left_mem hij.1 hij.2 hj]
  · by_cases hi : i.1 ∈ D <;> simp [hi, hj]

end Papers.arxiv_2604_13238
