module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15151.BendersFormulations

import PaperLib.Data.Fin.MonotoneCount
import Mathlib.Tactic.FinCases

/-!
# Equivalence of the Exponential-Sized Benders Formulations for Monotone DOMP

This module formalizes Section 3.1 of Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto
Torrejon, *Revisiting transportation problems under Monge costs with applications to the Discrete
Ordered Median Problem* (`arXiv:2602.15151` (`v1`)), establishing that the two exponential-sized
Benders formulations `(mDOMP_{sB1})` and `(mDOMP_{sB2})` have the exact same constraint count,
correspond bijectively through staircase grid paths on `Fin n × Fin (g + 1)`, produce identical
dual potentials and Benders cuts, and define identical feasible sets.

## Main declarations

- `Papers.arxiv_2602_15151.card_mDompSB1_constraints`,
  `Papers.arxiv_2602_15151.card_mDompSB2_constraints_raw`,
  `Papers.arxiv_2602_15151.card_mDompSB2_constraints`,
  `Papers.arxiv_2602_15151.lemma_num_constraints`,
  `Papers.arxiv_2602_15151.bendersConstraintEquiv`: stars-and-bars constraint count
  `(n + g - 1).choose (n - 1)` for both models (Lemma 3.5) and canonical Galois-connection
  equivalence between their constraint index sets.
- `Papers.arxiv_2602_15151.staircaseOfRowMap`,
  `Papers.arxiv_2602_15151.staircaseOfColMap`,
  `Papers.arxiv_2602_15151.isLeast_row_staircaseOfRowMap`,
  `Papers.arxiv_2602_15151.isGreatest_col_staircaseOfColMap`,
  `Papers.arxiv_2602_15151.staircaseOfRowMap_eq_staircaseOfColMap`,
  `Papers.arxiv_2602_15151.isGreatest_col_staircaseOfRowMap`,
  `Papers.arxiv_2602_15151.isLeast_row_staircaseOfColMap`: staircase path correspondence
  between row-indexed and column-indexed monotone mappings on `Fin n × Fin (g + 1)`.
- `Papers.arxiv_2602_15151.uB1_eq_uB2_bendersConstraintEquiv`,
  `Papers.arxiv_2602_15151.vB1_eq_vB2_bendersConstraintEquiv`,
  `Papers.arxiv_2602_15151.bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv`,
  `Papers.arxiv_2602_15151.bendersCut_constraintSets_eq`,
  `Papers.arxiv_2602_15151.bendersCut_funRange_eq`,
  `Papers.arxiv_2602_15151.mDompSB1Feasible_iff_mDompSB2Feasible`,
  `Papers.arxiv_2602_15151.feasibleSet_mDompSB1_eq_mDompSB2`: potential identities, identical
  Benders constraint ranges, and identical feasibility sets for `(mDOMP_{sB1})` and
  `(mDOMP_{sB2})` (Lemma 3.6).
- `Papers.arxiv_2602_15151.exists_cutEquivalence_witness`: concrete non-degenerate
  `(n, p, g) = (3, 2, 2)` witness verifying constraint counts, explicit `(f₁, f₂)` duality,
  staircase-path identity, potential equality, tight cut attainment, and identical feasibility.

## Source correspondence

Corresponds to `main.tex`, Section 3.1 (`lines 565–595`):
Lemma 3.5 (`\label{lemma_num_constraints}`, `lines 567–572`) and Lemma 3.6 (`lines 575–592`).
All proofs rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_15151

open scoped Finset

/-! ### 1. Constraint counts and Galois equivalence (Lemma 3.5) -/

private def mDompSB1PointedEquiv {n : ℕ} (hn : 0 < n) (c : Matrix (Fin n) (Fin n) ℝ) :
    {f : Fin n → Fin (numPosCosts c + 1) // Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} ≃
      {f : Fin n → Fin (numPosCosts c + 1) // Monotone f ∧ f ⟨0, hn⟩ = 0} where
  toFun f := ⟨f.1, f.2.1, f.2.2 hn⟩
  invFun f := ⟨f.1, f.2.1, fun _ ↦ f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality of the constraint index set of `(mDOMP_{sB1})` via `Nat.card`. -/
theorem natCard_mDompSB1_constraints {n : ℕ} (hn : 0 < n) (c : Matrix (Fin n) (Fin n) ℝ) :
    Nat.card {f : Fin n → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} =
      (n + numPosCosts c - 1).choose (n - 1) := by
  rw [Nat.card_congr (mDompSB1PointedEquiv hn c), Nat.card_eq_fintype_card,
    OrderHom.card_subtype_monotone_pointedZero_fin_fin (numPosCosts c) hn]

/-- Number of constraints of type `(mDOMP_{sB1})`: for `0 < n`, there are
`(n + numPosCosts c - 1).choose (n - 1)` monotone maps `Fin n → Fin (numPosCosts c + 1)`
sending `0` to `0`. -/
theorem card_mDompSB1_constraints {n : ℕ} (hn : 0 < n) (c : Matrix (Fin n) (Fin n) ℝ) :
    Fintype.card {f : Fin n → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} =
      (n + numPosCosts c - 1).choose (n - 1) := by
  rw [Fintype.card_congr (mDompSB1PointedEquiv hn c),
    OrderHom.card_subtype_monotone_pointedZero_fin_fin (numPosCosts c) hn]

/-- Raw stars-and-bars count of constraints of type `(mDOMP_{sB2})`:
`(n + numPosCosts c - 1).choose (numPosCosts c)`. -/
theorem card_mDompSB2_constraints_raw {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    Fintype.card {f : Fin (numPosCosts c) → Fin n // Monotone f} =
      (n + numPosCosts c - 1).choose (numPosCosts c) :=
  Tuple.card_monotone_fin_eq_choose (numPosCosts c) n

/-- Symmetric binomial count of constraints of type `(mDOMP_{sB2})` when `0 < n`:
`(n + numPosCosts c - 1).choose (n - 1)`. -/
theorem card_mDompSB2_constraints {n : ℕ} (hn : 0 < n) (c : Matrix (Fin n) (Fin n) ℝ) :
    Fintype.card {f : Fin (numPosCosts c) → Fin n // Monotone f} =
      (n + numPosCosts c - 1).choose (n - 1) :=
  OrderHom.card_subtype_monotone_fin_fin_symm (numPosCosts c) hn

/-- Lemma 3.5: both `(mDOMP_{sB1})` and `(mDOMP_{sB2})` have exactly
`(n + numPosCosts c - 1).choose (n - 1)` Benders constraints when `0 < n`. -/
theorem lemma_num_constraints {n : ℕ} (hn : 0 < n) (c : Matrix (Fin n) (Fin n) ℝ) :
    Fintype.card {f : Fin n → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} =
        (n + numPosCosts c - 1).choose (n - 1) ∧
      Fintype.card {f : Fin (numPosCosts c) → Fin n // Monotone f} =
        (n + numPosCosts c - 1).choose (n - 1) :=
  ⟨card_mDompSB1_constraints hn c, card_mDompSB2_constraints hn c⟩

/-- Canonical bijection between the constraint index sets of `(mDOMP_{sB1})` and
`(mDOMP_{sB2})` for `0 < n`, built from `mDompSB1IndexEquiv`, `OrderHom.pointedZeroFinEquiv`,
and `mDompSB2IndexEquiv`. -/
noncomputable def bendersConstraintEquiv {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    {f : Fin n → Fin (numPosCosts c + 1) // Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} ≃
      {f : Fin (numPosCosts c) → Fin n // Monotone f} :=
  ((mDompSB1IndexEquiv c hn).symm.trans
    (OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn)).trans (mDompSB2IndexEquiv c)

/-- Unapplied definitional equation for `bendersConstraintEquiv`. -/
lemma bendersConstraintEquiv_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    bendersConstraintEquiv c hn =
      ((mDompSB1IndexEquiv c hn).symm.trans
        (OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn)).trans (mDompSB2IndexEquiv c) := by
  rfl

/-- Evaluation of `bendersConstraintEquiv c hn` via `OrderHom.pointedZeroFinEquiv`. -/
lemma bendersConstraintEquiv_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0}) :
    bendersConstraintEquiv c hn f =
      mDompSB2IndexEquiv c
        (OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn
          ((mDompSB1IndexEquiv c hn).symm f)) := by
  rfl

/-- Underlying function of `bendersConstraintEquiv c hn f`. -/
@[simp, grind =]
lemma coe_bendersConstraintEquiv_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0}) :
    (bendersConstraintEquiv c hn f).1 =
      ⇑(OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn
        ((mDompSB1IndexEquiv c hn).symm f)) := by
  rw [bendersConstraintEquiv_apply, coe_mDompSB2IndexEquiv_apply]

/-- Inverse evaluation of `(bendersConstraintEquiv c hn).symm`. -/
lemma bendersConstraintEquiv_symm_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f}) :
    (bendersConstraintEquiv c hn).symm f =
      mDompSB1IndexEquiv c hn
        ((OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn).symm ⟨f.1, f.2⟩) := by
  change mDompSB1IndexEquiv c hn
    ((OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn).symm ((mDompSB2IndexEquiv c).symm f)) = _
  rw [mDompSB2IndexEquiv_symm_apply]

/-- Underlying function of `(bendersConstraintEquiv c hn).symm f`. -/
@[simp, grind =]
lemma coe_bendersConstraintEquiv_symm_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f}) :
    ((bendersConstraintEquiv c hn).symm f).1 =
      ⇑((OrderHom.pointedZeroFinEquiv n (numPosCosts c) hn).symm ⟨f.1, f.2⟩).1 := by
  rw [bendersConstraintEquiv_symm_apply, coe_mDompSB1IndexEquiv_apply]

/-- Galois connection characterization of `bendersConstraintEquiv`:
`f.1 l ≤ h.castSucc ↔ l ≤ (bendersConstraintEquiv c hn f).1 h`. -/
theorem bendersConstraintEquiv_le_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0})
    (l : Fin n) (h : Fin (numPosCosts c)) :
    f.1 l ≤ h.castSucc ↔ l ≤ (bendersConstraintEquiv c hn f).1 h := by
  rw [coe_bendersConstraintEquiv_apply,
    ← OrderHom.pointedZeroFinEquiv_le_iff hn ((mDompSB1IndexEquiv c hn).symm f) l h,
    mDompSB1IndexEquiv_symm_apply]
  rfl

/-- Strict-inequality Galois characterization of `bendersConstraintEquiv`:
`(bendersConstraintEquiv c hn f).1 h < l ↔ h.castSucc < f.1 l`. -/
theorem lt_bendersConstraintEquiv_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0})
    (l : Fin n) (h : Fin (numPosCosts c)) :
    (bendersConstraintEquiv c hn f).1 h < l ↔ h.castSucc < f.1 l := by
  rw [← not_le (a := l), ← not_le (a := f.1 l), bendersConstraintEquiv_le_iff]

/-- Galois connection characterization of `(bendersConstraintEquiv c hn).symm`:
`((bendersConstraintEquiv c hn).symm f).1 l ≤ h.castSucc ↔ l ≤ f.1 h`. -/
theorem bendersConstraintEquiv_symm_le_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f})
    (l : Fin n) (h : Fin (numPosCosts c)) :
    ((bendersConstraintEquiv c hn).symm f).1 l ≤ h.castSucc ↔ l ≤ f.1 h := by
  simpa using bendersConstraintEquiv_le_iff c hn ((bendersConstraintEquiv c hn).symm f) l h

/-- Strict-inequality Galois characterization of `(bendersConstraintEquiv c hn).symm`:
`h.castSucc < ((bendersConstraintEquiv c hn).symm f).1 l ↔ f.1 h < l`. -/
theorem lt_bendersConstraintEquiv_symm_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f})
    (l : Fin n) (h : Fin (numPosCosts c)) :
    h.castSucc < ((bendersConstraintEquiv c hn).symm f).1 l ↔ f.1 h < l := by
  simpa using
    (lt_bendersConstraintEquiv_iff c hn ((bendersConstraintEquiv c hn).symm f) l h).symm

/-! ### 2. Staircase path correspondence on `Fin n × Fin (g + 1)` (Lemma 3.6) -/

/-- The northwest-to-southeast staircase grid path `𝒜 ⊆ Fin n × Fin (g + 1)` determined by a
row-indexed monotone map `f : Fin n → Fin (g + 1)`. -/
def staircaseOfRowMap {n g : ℕ} (f : Fin n → Fin (g + 1)) : Set (Fin n × Fin (g + 1)) :=
  {(l, h) | f l ≤ h ∧ ∀ hl : l.val + 1 < n, h ≤ f ⟨l.val + 1, hl⟩}

/-- Unapplied definitional equation for `staircaseOfRowMap`. -/
lemma staircaseOfRowMap_def {n g : ℕ} (f : Fin n → Fin (g + 1)) :
    staircaseOfRowMap f =
      {(l, h) | f l ≤ h ∧ ∀ hl : l.val + 1 < n, h ≤ f ⟨l.val + 1, hl⟩} := by
  rfl

/-- Membership characterization for `staircaseOfRowMap`. -/
@[simp, grind =]
lemma mem_staircaseOfRowMap_iff {n g : ℕ} {f : Fin n → Fin (g + 1)}
    {lh : Fin n × Fin (g + 1)} :
    lh ∈ staircaseOfRowMap f ↔
      f lh.1 ≤ lh.2 ∧ ∀ hl : lh.1.val + 1 < n, lh.2 ≤ f ⟨lh.1.val + 1, hl⟩ := by
  rfl

/-- The northwest-to-southeast staircase grid path `𝒜 ⊆ Fin n × Fin (g + 1)` determined by a
column-indexed monotone map `f : Fin g → Fin n`. -/
def staircaseOfColMap {n g : ℕ} (f : Fin g → Fin n) : Set (Fin n × Fin (g + 1)) :=
  {(l, h) | (∀ hh : 0 < h.val, f ⟨h.val - 1, by omega⟩ ≤ l) ∧
    ∀ hh : h.val < g, l ≤ f ⟨h.val, hh⟩}

/-- Unapplied definitional equation for `staircaseOfColMap`. -/
lemma staircaseOfColMap_def {n g : ℕ} (f : Fin g → Fin n) :
    staircaseOfColMap f =
      {(l, h) | (∀ hh : 0 < h.val, f ⟨h.val - 1, by omega⟩ ≤ l) ∧
        ∀ hh : h.val < g, l ≤ f ⟨h.val, hh⟩} := by
  rfl

/-- Membership characterization for `staircaseOfColMap`. -/
@[simp, grind =]
lemma mem_staircaseOfColMap_iff {n g : ℕ} {f : Fin g → Fin n} {lh : Fin n × Fin (g + 1)} :
    lh ∈ staircaseOfColMap f ↔
      (∀ hh : 0 < lh.2.val, f ⟨lh.2.val - 1, by omega⟩ ≤ lh.1) ∧
        ∀ hh : lh.2.val < g, lh.1 ≤ f ⟨lh.2.val, hh⟩ := by
  rfl

/-- Along row `l`, `f l` is the least column index `(l, h)` lying on `staircaseOfRowMap f`. -/
theorem isLeast_row_staircaseOfRowMap {n g : ℕ} {f : Fin n → Fin (g + 1)} (hf : Monotone f)
    (l : Fin n) : IsLeast {h | (l, h) ∈ staircaseOfRowMap f} (f l) := by
  refine ⟨⟨le_rfl, fun hl ↦ hf (Fin.le_def.mpr (Nat.le_succ l.val))⟩, fun h hh ↦ ?_⟩
  exact hh.1

/-- Along column `h.castSucc`, `f h` is the greatest row index `(l, h.castSucc)` lying on
`staircaseOfColMap f`. -/
theorem isGreatest_col_staircaseOfColMap {n g : ℕ} {f : Fin g → Fin n} (hf : Monotone f)
    (h : Fin g) : IsGreatest {l | (l, h.castSucc) ∈ staircaseOfColMap f} (f h) := by
  refine ⟨⟨fun hh ↦ hf (Fin.le_def.mpr (by dsimp at hh ⊢; omega)), fun hh ↦ ?_⟩,
    fun l hl ↦ ?_⟩
  · have heq : (⟨h.castSucc.val, hh⟩ : Fin g) = h := Fin.ext rfl
    rw [heq]
  · exact hl.2 h.isLt

/-- A pointed-zero monotone map `f₁` and its Galois dual `OrderHom.pointedZeroFinEquiv n g hn f₁`
trace the exact same staircase grid path `𝒜 ⊆ Fin n × Fin (g + 1)`. -/
theorem staircaseOfRowMap_eq_staircaseOfColMap {n g : ℕ} (hn : 0 < n)
    (f₁ : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) :
    staircaseOfRowMap f₁.1 = staircaseOfColMap (OrderHom.pointedZeroFinEquiv n g hn f₁) := by
  ext ⟨l, h⟩
  simp only [mem_staircaseOfRowMap_iff, mem_staircaseOfColMap_iff]
  have hfst : f₁.1 l ≤ h ↔
      ∀ hh : h.val < g, l ≤ OrderHom.pointedZeroFinEquiv n g hn f₁ ⟨h.val, hh⟩ := by
    rcases Nat.lt_or_ge h.val g with hlt | hge
    · let k : Fin g := ⟨h.val, hlt⟩
      have hk : h = k.castSucc := Fin.ext rfl
      rw [hk, OrderHom.pointedZeroFinEquiv_le_iff hn f₁ l k]
      exact ⟨fun hle _ ↦ hle, fun H ↦ H hlt⟩
    · have hlast : h = Fin.last g := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hlast]
      exact ⟨fun _ hh ↦ absurd hh (by rw [Fin.val_last]; omega), fun _ ↦ Fin.le_last _⟩
  have hsnd : (∀ hl : l.val + 1 < n, h ≤ f₁.1 ⟨l.val + 1, hl⟩) ↔
      ∀ hh : 0 < h.val,
        OrderHom.pointedZeroFinEquiv n g hn f₁ ⟨h.val - 1, by omega⟩ ≤ l := by
    constructor
    · intro H hh
      set k : Fin g := ⟨h.val - 1, by omega⟩
      by_cases hl : l.val + 1 < n
      · set l' : Fin n := ⟨l.val + 1, hl⟩
        have hlt : k.castSucc < f₁.1 l' := by
          have hklt : k.castSucc.val < h.val := by
            rw [Fin.val_castSucc]
            dsimp [k]
            omega
          exact lt_of_lt_of_le (Fin.lt_def.mpr hklt) (H hl)
        have hnot : ¬ (l' ≤ OrderHom.pointedZeroFinEquiv n g hn f₁ k) := by
          rw [← OrderHom.pointedZeroFinEquiv_le_iff hn f₁ l' k]
          exact not_le_of_gt hlt
        change OrderHom.pointedZeroFinEquiv n g hn f₁ k ≤ l
        rw [Fin.le_def] at hnot ⊢
        have hl'v : l'.val = l.val + 1 := rfl
        omega
      · exact Fin.le_def.mpr (by
          have := (OrderHom.pointedZeroFinEquiv n g hn f₁ ⟨h.val - 1, by omega⟩).isLt
          omega)
    · intro H hl
      by_cases hh : 0 < h.val
      · set l' : Fin n := ⟨l.val + 1, hl⟩
        set k : Fin g := ⟨h.val - 1, by omega⟩
        have hnot : ¬ (l' ≤ OrderHom.pointedZeroFinEquiv n g hn f₁ k) := by
          have hle : OrderHom.pointedZeroFinEquiv n g hn f₁ k ≤ l := H hh
          rw [Fin.le_def] at hle ⊢
          have hl'v : l'.val = l.val + 1 := rfl
          omega
        rw [← OrderHom.pointedZeroFinEquiv_le_iff hn f₁ l' k] at hnot
        have hlt := lt_of_not_ge hnot
        rw [Fin.lt_def, Fin.val_castSucc] at hlt
        have hkv : k.val = h.val - 1 := rfl
        change h ≤ f₁.1 l'
        rw [Fin.le_def]
        omega
      · have h0 : h = 0 := Fin.ext (Nat.eq_zero_of_not_pos hh)
        rw [h0]
        exact Fin.zero_le _
  exact (and_congr hfst hsnd).trans and_comm

/-- Inverse staircase path identity: any column-indexed monotone map `f₂ : Fin g →o Fin n`
traces the same grid path as `(OrderHom.pointedZeroFinEquiv n g hn).symm f₂`. -/
theorem staircaseOfColMap_eq_staircaseOfRowMap {n g : ℕ} (hn : 0 < n) (f₂ : Fin g →o Fin n) :
    staircaseOfColMap f₂ =
      staircaseOfRowMap ((OrderHom.pointedZeroFinEquiv n g hn).symm f₂).1 := by
  simpa using (staircaseOfRowMap_eq_staircaseOfColMap hn
    ((OrderHom.pointedZeroFinEquiv n g hn).symm f₂)).symm

/-- Any constraint index `f` of `(mDOMP_{sB1})` traces the exact same staircase path as its
image `bendersConstraintEquiv c hn f` in `(mDOMP_{sB2})`. -/
theorem staircaseOfRowMap_eq_staircaseOfColMap_bendersConstraintEquiv {n : ℕ}
    (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0}) :
    staircaseOfRowMap f.1 = staircaseOfColMap (bendersConstraintEquiv c hn f).1 := by
  have h := staircaseOfRowMap_eq_staircaseOfColMap hn ((mDompSB1IndexEquiv c hn).symm f)
  rw [mDompSB1IndexEquiv_symm_apply] at h
  rw [coe_bendersConstraintEquiv_apply]
  exact h

/-- Maximum row index on `staircaseOfRowMap f₁.1` at column `h.castSucc` recovers
`OrderHom.pointedZeroFinEquiv n g hn f₁ h`. -/
theorem isGreatest_col_staircaseOfRowMap {n g : ℕ} (hn : 0 < n)
    (f₁ : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) (h : Fin g) :
    IsGreatest {l | (l, h.castSucc) ∈ staircaseOfRowMap f₁.1}
      (OrderHom.pointedZeroFinEquiv n g hn f₁ h) := by
  rw [staircaseOfRowMap_eq_staircaseOfColMap hn f₁]
  exact isGreatest_col_staircaseOfColMap (OrderHom.pointedZeroFinEquiv n g hn f₁).monotone h

/-- Minimum column index on `staircaseOfColMap f₂` at row `l` recovers
`((OrderHom.pointedZeroFinEquiv n g hn).symm f₂).1 l`. -/
theorem isLeast_row_staircaseOfColMap {n g : ℕ} (hn : 0 < n) (f₂ : Fin g →o Fin n)
    (l : Fin n) :
    IsLeast {h | (l, h) ∈ staircaseOfColMap f₂}
      (((OrderHom.pointedZeroFinEquiv n g hn).symm f₂).1 l) := by
  rw [staircaseOfColMap_eq_staircaseOfRowMap hn f₂]
  exact isLeast_row_staircaseOfRowMap
    ((OrderHom.pointedZeroFinEquiv n g hn).symm f₂).1.monotone l

/-! ### 3. Cut equivalence and identical feasibility sets (Lemma 3.6) -/

private lemma costLevel_sub_eq_sum_diff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    {h₁ h₂ : Fin (numPosCosts c + 1)} (hh : h₁ ≤ h₂) :
    costLevel c h₂ - costLevel c h₁ =
      ∑ m : Fin (numPosCosts c) with h₁.val ≤ m.val ∧ m.val < h₂.val,
        (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, h₂.val = h₁.val + d :=
    ⟨h₂.val - h₁.val, by have := Fin.le_def.mp hh; omega⟩
  induction d generalizing h₂ with
  | zero =>
    have h₁₂ : h₁ = h₂ := Fin.ext (by omega)
    subst h₁₂; rw [sub_self]; symm
    exact Finset.sum_eq_zero fun m hm ↦ by simp only [Finset.mem_filter] at hm; omega
  | succ d ih =>
    let h' : Fin (numPosCosts c + 1) := ⟨h₂.val - 1, by omega⟩
    let m₀ : Fin (numPosCosts c) := ⟨h₂.val - 1, by omega⟩
    have hh' : h₁ ≤ h' := Fin.le_def.mpr (by dsimp [h']; omega)
    have hdv' : h'.val = h₁.val + d := by dsimp [h']; omega
    have hih := ih hh' hdv'
    have hfilt :
        (Finset.univ.filter fun m : Fin (numPosCosts c) ↦ h₁.val ≤ m.val ∧ m.val < h₂.val) =
        insert m₀ (Finset.univ.filter fun m : Fin (numPosCosts c) ↦
          h₁.val ≤ m.val ∧ m.val < h'.val) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      have hm₀ : m₀.val = h₂.val - 1 := rfl
      have hh'v : h'.val = h₂.val - 1 := rfl
      omega
    have hnotMem :
        m₀ ∉ (Finset.univ.filter fun m : Fin (numPosCosts c) ↦
          h₁.val ≤ m.val ∧ m.val < h'.val) := by simp [m₀, h']
    rw [hfilt, Finset.sum_insert hnotMem, ← hih]
    have hstep1 : (⟨m₀.val + 1, by omega⟩ : Fin (numPosCosts c + 1)) = h₂ :=
      Fin.ext (by dsimp [m₀]; omega)
    have hstep0 : (⟨m₀.val, by omega⟩ : Fin (numPosCosts c + 1)) = h' := rfl
    rw [hstep1, hstep0]; ring

private lemma costLevel_eq_sum_diff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin (numPosCosts c + 1)) :
    costLevel c h =
      ∑ m : Fin (numPosCosts c) with m.val < h.val,
        (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩) := by
  have hsub := costLevel_sub_eq_sum_diff c (Fin.zero_le h)
  rw [costLevel_zero, sub_zero] at hsub; rw [hsub]; simp

private lemma sum_Ioc_sub_eq {n : ℕ} (lam : Fin n → ℝ) {a b : Fin n} (hab : a < b) :
    ∑ k : Fin n with a < k ∧ k ≤ b, (lam k - lam ⟨k.val - 1, by omega⟩) = lam b - lam a := by
  have hIic : Finset.Iic a ⊆ Finset.Iic b := Finset.Iic_subset_Iic.mpr hab.le
  have hsdiff : ({k : Fin n | a < k ∧ k ≤ b} : Finset (Fin n)) =
      Finset.Iic b \ Finset.Iic a := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_Iic]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, not_le_of_gt h1⟩, fun ⟨h2, h1⟩ ↦ ⟨lt_of_not_ge h1, h2⟩⟩
  have hcongr : ∑ k ∈ Finset.Iic b \ Finset.Iic a, (lam k - lam ⟨k.val - 1, by omega⟩) =
      ∑ k ∈ Finset.Iic b \ Finset.Iic a, vecDiff lam k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkgt : a < k := by rw [← hsdiff, Finset.mem_filter] at hk; exact hk.2.1
    have hk0 : k.val ≠ 0 := by have : a.val < k.val := Fin.lt_def.mp hkgt; omega
    rw [vecDiff_apply, dite_eq_right_iff.mpr fun h ↦ absurd h hk0]
  rw [hsdiff, hcongr]
  have hsum := Finset.sum_sdiff hIic (f := vecDiff lam)
  rw [sum_Iic_vecDiff, sum_Iic_vecDiff] at hsum; linarith

/-- Row potential equality under `bendersConstraintEquiv`: for any `0 < n`, `lam`, and pointed
monotone `f`, `uB1 c lam f.1 = uB2 c lam (bendersConstraintEquiv c hn f).1`. -/
theorem uB1_eq_uB2_bendersConstraintEquiv {n : ℕ} (hn : 0 < n) (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0}) :
    uB1 c lam f.1 = uB2 c lam (bendersConstraintEquiv c hn f).1 := by
  ext l; rw [uB1_apply, uB2_apply]
  let f₂ := (bendersConstraintEquiv c hn f).1
  change ∑ k : Fin n with 0 < k.val ∧ k ≤ l,
      (lam k - lam ⟨k.val - 1, by omega⟩) * costLevel c (f.1 k) =
    ∑ m : Fin (numPosCosts c) with f₂ m < l,
      (lam l - lam (f₂ m)) *
        (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩)
  have hterm : ∀ k : Fin n,
      (if 0 < k.val ∧ k ≤ l then
        (lam k - lam ⟨k.val - 1, by omega⟩) * costLevel c (f.1 k)
       else 0) =
        ∑ m : Fin (numPosCosts c),
          if (0 < k.val ∧ k ≤ l) ∧ m.val < (f.1 k).val then
            (lam k - lam ⟨k.val - 1, by omega⟩) *
              (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩)
          else 0 := fun k ↦ by
    by_cases hk : 0 < k.val ∧ k ≤ l
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hk h', costLevel_eq_sum_diff c (f.1 k),
        Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [hk]
    · simp [hk]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hiff : ∀ k : Fin n, ((0 < k.val ∧ k ≤ l) ∧ m.val < (f.1 k).val) ↔ (f₂ m < k ∧ k ≤ l) :=
    fun k ↦ by
      have hm : m.val < (f.1 k).val ↔ f₂ m < k := by
        have hlt : m.castSucc < f.1 k ↔ m.val < (f.1 k).val := by simp [Fin.lt_def]
        rw [← hlt]; exact (lt_bendersConstraintEquiv_iff c hn f k m).symm
      exact ⟨fun ⟨⟨_, hkl⟩, hmf⟩ ↦ ⟨hm.mp hmf, hkl⟩, fun ⟨hfk, hkl⟩ ↦
        ⟨⟨lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hfk), hkl⟩, hm.mpr hfk⟩⟩
  have hcongr : ∀ k : Fin n,
      (if (0 < k.val ∧ k ≤ l) ∧ m.val < (f.1 k).val then
        (lam k - lam ⟨k.val - 1, by omega⟩) *
          (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩)
       else 0) =
      (if f₂ m < k ∧ k ≤ l then lam k - lam ⟨k.val - 1, by omega⟩ else 0) *
        (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩) := fun k ↦ by
    by_cases h1 : f₂ m < k ∧ k ≤ l
    · have h0 : (0 < k.val ∧ k ≤ l) ∧ m.val < (f.1 k).val := (hiff k).mpr h1
      simp [h0, h1]
    · have h0 : ¬ ((0 < k.val ∧ k ≤ l) ∧ m.val < (f.1 k).val) := fun h ↦ h1 ((hiff k).mp h)
      simp [h0, h1]
  rw [Finset.sum_congr rfl fun k _ ↦ hcongr k, ← Finset.sum_mul, ← Finset.sum_filter]
  by_cases hml : f₂ m < l
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hml h, sum_Ioc_sub_eq lam hml]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hml]
    have hzero : (∑ k : Fin n with f₂ m < k ∧ k ≤ l, (lam k - lam ⟨k.val - 1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        obtain ⟨hfk, hkl⟩ := (Finset.mem_filter.mp hk).2
        exact absurd (lt_of_lt_of_le hfk hkl) hml
    rw [hzero, zero_mul]

/-- Inverse row potential equality under `(bendersConstraintEquiv c hn).symm`. -/
theorem uB2_eq_uB1_bendersConstraintEquiv_symm {n : ℕ} (hn : 0 < n)
    (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f}) :
    uB2 c lam f.1 = uB1 c lam ((bendersConstraintEquiv c hn).symm f).1 := by
  simpa using
    (uB1_eq_uB2_bendersConstraintEquiv hn c lam ((bendersConstraintEquiv c hn).symm f)).symm

/-- Column potential equality under `bendersConstraintEquiv`: for any `0 < n`, `lam`, and pointed
monotone `f`, `vB1 c lam f.1 = vB2 c lam (bendersConstraintEquiv c hn f).1`. -/
theorem vB1_eq_vB2_bendersConstraintEquiv {n : ℕ} (hn : 0 < n) (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0}) :
    vB1 c lam f.1 = vB2 c lam (bendersConstraintEquiv c hn f).1 := by
  ext h; rw [vB1_apply, vB2_apply]
  let f₂ := (bendersConstraintEquiv c hn f).1
  change ∑ k : Fin n with f.1 k < h, vecDiff lam k * (costLevel c h - costLevel c (f.1 k)) =
    ∑ m : Fin (numPosCosts c) with m.val < h.val,
      lam (f₂ m) * (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩)
  have hterm : ∀ k : Fin n,
      (if f.1 k < h then vecDiff lam k * (costLevel c h - costLevel c (f.1 k)) else 0) =
        ∑ m : Fin (numPosCosts c),
          if f.1 k < h ∧ ((f.1 k).val ≤ m.val ∧ m.val < h.val) then
            vecDiff lam k * (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩)
          else 0 := fun k ↦ by
    by_cases hkh : f.1 k < h
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hkh h',
        costLevel_sub_eq_sum_diff c hkh.le, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [hkh]
    · simp [hkh]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hiff : ∀ k : Fin n,
      (f.1 k < h ∧ ((f.1 k).val ≤ m.val ∧ m.val < h.val)) ↔ (m.val < h.val ∧ k ≤ f₂ m) :=
    fun k ↦ by
      have hm : (f.1 k).val ≤ m.val ↔ k ≤ f₂ m := by
        have hle : f.1 k ≤ m.castSucc ↔ (f.1 k).val ≤ m.val := by simp [Fin.le_def]
        rw [← hle]; exact bendersConstraintEquiv_le_iff c hn f k m
      exact ⟨fun ⟨_, hkm, hmh⟩ ↦ ⟨hmh, hm.mp hkm⟩, fun ⟨hmh, hkf⟩ ↦
        have hkm := hm.mpr hkf; ⟨Fin.lt_def.mpr (lt_of_le_of_lt hkm hmh), hkm, hmh⟩⟩
  have hcongr : ∀ k : Fin n,
      (if f.1 k < h ∧ ((f.1 k).val ≤ m.val ∧ m.val < h.val) then
        vecDiff lam k * (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩)
       else 0) =
      (if m.val < h.val then (if k ≤ f₂ m then vecDiff lam k else 0) else 0) *
        (costLevel c ⟨m.val + 1, by omega⟩ - costLevel c ⟨m.val, by omega⟩) := fun k ↦ by
    by_cases hmh : m.val < h.val <;> by_cases hkf : k ≤ f₂ m
    · have h0 : f.1 k < h ∧ ((f.1 k).val ≤ m.val ∧ m.val < h.val) := (hiff k).mpr ⟨hmh, hkf⟩
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd h0 h',
        ite_eq_left_iff.mpr fun h' ↦ absurd hmh h', ite_eq_left_iff.mpr fun h' ↦ absurd hkf h']
    · have h0 : ¬ (f.1 k < h ∧ ((f.1 k).val ≤ m.val ∧ m.val < h.val)) :=
        fun h ↦ hkf ((hiff k).mp h).2
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0,
        ite_eq_left_iff.mpr fun h' ↦ absurd hmh h',
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hkf, zero_mul]
    · have h0 : ¬ (f.1 k < h ∧ ((f.1 k).val ≤ m.val ∧ m.val < h.val)) :=
        fun h ↦ hmh ((hiff k).mp h).1
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hmh, zero_mul]
    · have h0 : ¬ (f.1 k < h ∧ ((f.1 k).val ≤ m.val ∧ m.val < h.val)) :=
        fun h ↦ hmh ((hiff k).mp h).1
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hmh, zero_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hcongr k, ← Finset.sum_mul]
  by_cases hmh : m.val < h.val
  · simp only [hmh, ↓reduceIte]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ k ≤ f₂ m) = Finset.Iic (f₂ m) := by
      ext k; simp
    have hIic : (∑ k : Fin n, if k ≤ f₂ m then vecDiff lam k else 0) = lam (f₂ m) := by
      rw [← Finset.sum_filter, hfilt, sum_Iic_vecDiff]
    rw [hIic]
  · simp [hmh]

/-- Inverse column potential equality under `(bendersConstraintEquiv c hn).symm`. -/
theorem vB2_eq_vB1_bendersConstraintEquiv_symm {n : ℕ} (hn : 0 < n)
    (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f}) :
    vB2 c lam f.1 = vB1 c lam ((bendersConstraintEquiv c hn).symm f).1 := by
  simpa using
    (vB1_eq_vB2_bendersConstraintEquiv hn c lam ((bendersConstraintEquiv c hn).symm f)).symm

/-- Exact cut RHS equality under `bendersConstraintEquiv`: for `0 < n` and nonnegative `c`,
the Benders cuts induced by `f` in `(mDOMP_{sB1})` and `bendersConstraintEquiv c hn f` in
`(mDOMP_{sB2})` are identical. -/
theorem bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv {n : ℕ} (hn : 0 < n)
    {c : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0})
    (x : Matrix (Fin n) (Fin n) ℝ) :
    bendersCutB1 c lam f.1 x = bendersCutB2 c lam (bendersConstraintEquiv c hn f).1 x := by
  rw [← staircaseBendersCut_uB1_vB1 hc lam f.2.2 x (fun _ ↦ 0),
    ← staircaseBendersCut_uB2_vB2 hc lam (bendersConstraintEquiv c hn f).1 x (fun _ ↦ 0),
    uB1_eq_uB2_bendersConstraintEquiv hn c lam f,
    vB1_eq_vB2_bendersConstraintEquiv hn c lam f]

/-- Inverse cut RHS equality under `(bendersConstraintEquiv c hn).symm`. -/
theorem bendersCutB2_eq_bendersCutB1_bendersConstraintEquiv_symm {n : ℕ} (hn : 0 < n)
    {c : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f})
    (x : Matrix (Fin n) (Fin n) ℝ) :
    bendersCutB2 c lam f.1 x = bendersCutB1 c lam ((bendersConstraintEquiv c hn).symm f).1 x := by
  simpa using
    (bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv hn hc lam
      ((bendersConstraintEquiv c hn).symm f) x).symm

/-- Lemma 3.6 (pointwise constraint-set equality): at any `x`, the set of Benders cut RHS
values of `(mDOMP_{sB1})` equals that of `(mDOMP_{sB2})`. -/
theorem bendersCut_constraintSets_eq {n : ℕ} (hn : 0 < n) {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℝ) :
    Set.range (fun f : {f : Fin n → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} ↦ bendersCutB1 c lam f.1 x) =
      Set.range (fun f : {f : Fin (numPosCosts c) → Fin n // Monotone f} ↦
        bendersCutB2 c lam f.1 x) := by
  ext r
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨bendersConstraintEquiv c hn f,
      (bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv hn hc lam f x).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨(bendersConstraintEquiv c hn).symm f,
      (bendersCutB2_eq_bendersCutB1_bendersConstraintEquiv_symm hn hc lam f x).symm⟩

/-- Lemma 3.6 (functional constraint-set equality): the family of Benders cut functions
`x ↦ bendersCutB1 c lam f.1 x` of `(mDOMP_{sB1})` coincides identically with
`x ↦ bendersCutB2 c lam f.1 x` of `(mDOMP_{sB2})`. -/
theorem bendersCut_funRange_eq {n : ℕ} (hn : 0 < n) {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) :
    Set.range (fun f : {f : Fin n → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} ↦ bendersCutB1 c lam f.1) =
      Set.range (fun f : {f : Fin (numPosCosts c) → Fin n // Monotone f} ↦
        bendersCutB2 c lam f.1) := by
  ext cut
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨bendersConstraintEquiv c hn f, funext fun x ↦ ?_⟩
    exact (bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv hn hc lam f x).symm
  · rintro ⟨f, rfl⟩
    refine ⟨(bendersConstraintEquiv c hn).symm f, funext fun x ↦ ?_⟩
    exact (bendersCutB2_eq_bendersCutB1_bendersConstraintEquiv_symm hn hc lam f x).symm

private lemma numPosCosts_zero_of_n_zero (c : Matrix (Fin 0) (Fin 0) ℝ) :
    numPosCosts c = 0 := by
  rw [numPosCosts_def, posCostFinset_def]
  simp

/-- Lemma 3.6 (feasibility equivalence): for all `n, p : ℕ` (including `n = 0`) and nonnegative
cost matrix `c`, `(theta, x, y)` is feasible for `(mDOMP_{sB1})` if and only if it is feasible
for `(mDOMP_{sB2})`. -/
theorem mDompSB1Feasible_iff_mDompSB2Feasible {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    MDompSB1Feasible p c lam theta x y ↔ MDompSB2Feasible p c lam theta x y := by
  rw [mDompSB1Feasible_iff, mDompSB2Feasible_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : numPosCosts c = 0 := numPosCosts_zero_of_n_zero c
    have hcut1 : ∀ f : Fin 0 → Fin (numPosCosts c + 1), bendersCutB1 c lam f x = 0 := fun f ↦ by
      rw [bendersCutB1_apply]
      exact Fin.sum_univ_zero _
    have hcut2 : ∀ f : Fin (numPosCosts c) → Fin 0, bendersCutB2 c lam f x = 0 := fun f ↦ by
      rw [bendersCutB2_apply]
      exact Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)
    let f₁₀ : {f : Fin 0 → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < 0, f ⟨0, hn'⟩ = 0} :=
      ⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a, fun hn' ↦ absurd hn' (lt_irrefl 0)⟩
    let f₂₀ : {f : Fin (numPosCosts c) → Fin 0 // Monotone f} :=
      ⟨fun k ↦ absurd k.isLt (by omega), fun a _ _ ↦ absurd a.isLt (by omega)⟩
    refine and_congr Iff.rfl ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
    · have h1 := h f₁₀
      rw [hcut1] at h1
      rw [hcut2]
      exact h1
    · have h2 := h f₂₀
      rw [hcut2] at h2
      rw [hcut1]
      exact h2
  · refine and_congr Iff.rfl ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
    · rw [bendersCutB2_eq_bendersCutB1_bendersConstraintEquiv_symm hn hc lam f x]
      exact h ((bendersConstraintEquiv c hn).symm f)
    · rw [bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv hn hc lam f x]
      exact h (bendersConstraintEquiv c hn f)

/-- Lemma 3.6 (feasible set equality): for all `n, p : ℕ` and nonnegative cost matrix `c`, the
feasible sets of `(mDOMP_{sB1})` and `(mDOMP_{sB2})` in
`ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)` are identical. -/
theorem feasibleSet_mDompSB1_eq_mDompSB2 {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) :
    {txy : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) |
        MDompSB1Feasible p c lam txy.1 txy.2.1 txy.2.2} =
      {txy : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) |
        MDompSB2Feasible p c lam txy.1 txy.2.1 txy.2.2} := by
  ext ⟨theta, x, y⟩
  exact mDompSB1Feasible_iff_mDompSB2Feasible hc lam theta x y

/-! ### 4. Non-degenerate `(n, p, g) = (3, 2, 2)` witness -/

private lemma witness_fin3_pair_cases (Y : Finset (Fin 3)) (hcard : Y.card = 2) :
    Y = ({0, 1} : Finset (Fin 3)) ∨ Y = ({0, 2} : Finset (Fin 3)) ∨
      Y = ({1, 2} : Finset (Fin 3)) := by
  have hmem : Y ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hcard⟩
  have hlist : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
  rw [hlist] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Non-degenerate `(n, p, g) = (3, 2, 2)` witness verifying Lemma 3.5 and Lemma 3.6 on concrete
`c = !![0, 1, 2; 1, 0, 1; 2, 1, 0]` (`numPosCosts c = 2`), mixed-sign strictly antitone weights
`lam = ![3, 1, -1]`, explicit dual constraint pair `f₁ ↔ ![0, 1, 2]` and `f₂ ↔ ![0, 1]` with
matching staircase path and dual potentials, tight cut attainment, and identical optimal
feasibility at `dompOptVal c lam 2 = -1`. -/
theorem exists_cutEquivalence_witness :
    ∃ (c : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ)
      (f₁ : {f : Fin 3 → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn : 0 < 3, f ⟨0, hn⟩ = 0})
      (f₂ : {f : Fin (numPosCosts c) → Fin 3 // Monotone f})
      (theta : ℝ) (x : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ)
      (hY : (openedFacilities y).Nonempty)
      (f₁Opt : {f : Fin 3 → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn : 0 < 3, f ⟨0, hn⟩ = 0})
      (f₂Opt : {f : Fin (numPosCosts c) → Fin 3 // Monotone f}),
      (∀ i j, 0 ≤ c i j) ∧ numPosCosts c = 2 ∧ Antitone lam ∧ 0 < lam 0 ∧ lam 2 < 0 ∧
        Fintype.card {f : Fin 3 → Fin (numPosCosts c + 1) //
          Monotone f ∧ ∀ hn' : 0 < 3, f ⟨0, hn'⟩ = 0} = 6 ∧
        Fintype.card {f : Fin (numPosCosts c) → Fin 3 // Monotone f} = 6 ∧
        (3 + numPosCosts c - 1).choose (3 - 1) = 6 ∧
        (∀ l : Fin 3, (f₁.1 l).val = l.val) ∧
        (∀ h : Fin (numPosCosts c), (f₂.1 h).val = h.val) ∧
        bendersConstraintEquiv c (by decide) f₁ = f₂ ∧
        staircaseOfRowMap f₁.1 = staircaseOfColMap f₂.1 ∧
        uB1 c lam f₁.1 = uB2 c lam f₂.1 ∧
        vB1 c lam f₁.1 = vB2 c lam f₂.1 ∧
        bendersCutB1 c lam f₁.1 x = bendersCutB2 c lam f₂.1 x ∧
        MDompSB1Feasible 2 c lam theta x y ∧
        MDompSB2Feasible 2 c lam theta x y ∧
        (openedFacilities y).card = 2 ∧
        theta = dompOptVal c lam 2 ∧
        dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam 2 ∧
        dompOptVal c lam 2 = -1 ∧
        bendersConstraintEquiv c (by decide) f₁Opt = f₂Opt ∧
        bendersCutB1 c lam f₁Opt.1 x = theta ∧
        bendersCutB2 c lam f₂Opt.1 x = theta ∧
        (∀ theta' x' y',
          (MDompSB1Feasible 2 c lam theta' x' y' ↔ MDompSB2Feasible 2 c lam theta' x' y') ∧
            (MDompSB1Feasible 2 c lam theta' x' y' → theta ≤ theta')) := by
  let c : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 2; 1, 0, 1; 2, 1, 0]
  let lam : Fin 3 → ℝ := ![3, 1, -1]
  have hc : ∀ i j : Fin 3, 0 ≤ c i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [c]
  have hposFin : posCostFinset c = ({1, 2} : Finset ℝ) := by
    ext v
    simp only [mem_posCostFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, j, hij⟩, hv⟩
      have hcases : c i j = 0 ∨ c i j = 1 ∨ c i j = 2 := by
        fin_cases i <;> fin_cases j <;> norm_num [c]
      rw [hij] at hcases
      rcases hcases with rfl | rfl | rfl
      · exact absurd hv (lt_irrefl 0)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, 1, by simp [c]⟩, by norm_num⟩
      · exact ⟨⟨0, 2, by simp [c]⟩, by norm_num⟩
  have hnumPos : numPosCosts c = 2 := by
    rw [numPosCosts_def, hposFin, Finset.card_pair (by norm_num)]
  have hlam : Antitone lam := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢; norm_num
  have hcard1 :
      Fintype.card {f : Fin 3 → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < 3, f ⟨0, hn'⟩ = 0} = 6 := by
    rw [card_mDompSB1_constraints (by decide) c, hnumPos]; decide
  have hcard2 : Fintype.card {f : Fin (numPosCosts c) → Fin 3 // Monotone f} = 6 := by
    rw [card_mDompSB2_constraints (by decide) c, hnumPos]; decide
  have hchoose : (3 + numPosCosts c - 1).choose (3 - 1) = 6 := by
    rw [hnumPos]; decide
  let f₁ : {f : Fin 3 → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn : 0 < 3, f ⟨0, hn⟩ = 0} :=
    ⟨fun l ↦ ⟨l.val, by omega⟩, fun a b hab ↦ Fin.le_def.mpr hab, fun _ ↦ Fin.ext rfl⟩
  let f₂ : {f : Fin (numPosCosts c) → Fin 3 // Monotone f} :=
    ⟨fun h ↦ ⟨h.val, by omega⟩, fun a b hab ↦ Fin.le_def.mpr hab⟩
  have heq_f : bendersConstraintEquiv c (by decide) f₁ = f₂ := by
    ext h
    refine le_antisymm ?_ (Fin.le_def.mpr ?_)
    · by_contra hgt
      push Not at hgt
      let l' : Fin 3 := ⟨h.val + 1, by omega⟩
      have hle' : l' ≤ (bendersConstraintEquiv c (by decide) f₁).1 h :=
        Fin.le_def.mpr (by dsimp [f₂, l'] at hgt ⊢; omega)
      have hbad := (bendersConstraintEquiv_le_iff c (by decide) f₁ l' h).mpr hle'
      rw [Fin.le_def] at hbad
      dsimp [f₁, l'] at hbad
      omega
    · have hle : f₁.1 (f₂.1 h) ≤ h.castSucc :=
        Fin.le_def.mpr (by dsimp [f₁, f₂]; exact le_rfl)
      exact Fin.le_def.mp ((bendersConstraintEquiv_le_iff c (by decide) f₁ (f₂.1 h) h).mp hle)
  have hstair : staircaseOfRowMap f₁.1 = staircaseOfColMap f₂.1 := by
    rw [← heq_f]
    exact staircaseOfRowMap_eq_staircaseOfColMap_bendersConstraintEquiv c (by decide) f₁
  have hu : uB1 c lam f₁.1 = uB2 c lam f₂.1 := by
    rw [← heq_f]
    exact uB1_eq_uB2_bendersConstraintEquiv (by decide) c lam f₁
  have hv : vB1 c lam f₁.1 = vB2 c lam f₂.1 := by
    rw [← heq_f]
    exact vB1_eq_vB2_bendersConstraintEquiv (by decide) c lam f₁
  have hY01_ne : ({0, 1} : Finset (Fin 3)).Nonempty := Finset.insert_nonempty 0 {1}
  have ha01 : allocCost c {0, 1} hY01_ne = fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0 := by
    ext i; fin_cases i <;> simp [allocCost_apply, c]
  have hobj01 : dompCombObj c lam {0, 1} hY01_ne = -1 := by
    have hmon : Monotone (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    rw [dompCombObj_apply, ha01, orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_three]
    norm_num [lam]
  have hopt_val : dompOptVal c lam 2 = -1 := by
    refine le_antisymm ((dompOptVal_le c lam {0, 1} hY01_ne (by decide)).trans_eq hobj01) ?_
    refine le_dompOptVal c lam (by decide) (by decide) fun Y hY hcard ↦ ?_
    rcases witness_fin3_pair_cases Y hcard with rfl | rfl | rfl
    · linarith [hobj01]
    · have ha02 : allocCost c {0, 2} hY = fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 0 := by
        ext i; fin_cases i <;> simp [allocCost_apply, c]
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hmon : Monotone ((fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 0) ∘ σ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [σ, Equiv.swap_apply_def] at hab ⊢
      rw [dompCombObj_apply, ha02, ← orderedMedianFun_comp_perm lam _ σ,
        orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_three]
      simp only [Function.comp_apply, σ, Equiv.swap_apply_def, lam, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    · have ha12 : allocCost c {1, 2} hY = fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0 := by
        ext i; fin_cases i <;> simp [allocCost_apply, c]
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      have hmon : Monotone ((fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0) ∘ σ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [σ, Equiv.swap_apply_def] at hab ⊢
      rw [dompCombObj_apply, ha12, ← orderedMedianFun_comp_perm lam _ σ,
        orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_three]
      simp only [Function.comp_apply, σ, Equiv.swap_apply_def, lam, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  obtain ⟨theta, x, y, hY, hfeas1, hcardY, htheta, hcomb, hmin⟩ :=
    exists_mDompSB1_optimal (c := c) (lam := lam) (p := 2) (by decide) (by decide) hc hlam
  have hxy := hfeas1.mem_pMedianIntSet
  have hfeas2 : MDompSB2Feasible 2 c lam theta x y :=
    (mDompSB1Feasible_iff_mDompSB2Feasible hc lam theta x y).mp hfeas1
  have hcut_eq : bendersCutB1 c lam f₁.1 x = bendersCutB2 c lam f₂.1 x := by
    rw [← heq_f]
    exact bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv (by decide) hc lam f₁ x
  have hq : 0 < numPosCosts c + 1 := Nat.succ_pos (numPosCosts c)
  let f₁Opt : {f : Fin 3 → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn : 0 < 3, f ⟨0, hn⟩ = 0} :=
    ⟨nwRowStart (fun _ : Fin 3 ↦ (1 : ℝ)) (costLevelDemand c x) hq,
      nwRowStart_monotone hq (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy)
        (sum_ones_eq_sum_costLevelDemand hc hxy),
      fun hn ↦ nwRowStart_zero _ _ hn hq⟩
  let f₂Opt : {f : Fin (numPosCosts c) → Fin 3 // Monotone f} :=
    bendersConstraintEquiv c (by decide) f₁Opt
  have hcut1Opt : bendersCutB1 c lam f₁Opt.1 x = theta := by
    rw [htheta, ← hcomb]
    exact bendersCutB1_nwRowStart_eq_dompCombObj hxy (by decide) hc hlam
  have hcut2Opt : bendersCutB2 c lam f₂Opt.1 x = theta := by
    rw [← bendersCutB1_eq_bendersCutB2_bendersConstraintEquiv (by decide) hc lam f₁Opt x,
      hcut1Opt]
  exact ⟨c, lam, f₁, f₂, theta, x, y, hY, f₁Opt, f₂Opt, hc, hnumPos, hlam,
    by norm_num [lam], by norm_num [lam], hcard1, hcard2, hchoose,
    fun _ ↦ rfl, fun _ ↦ rfl, heq_f, hstair, hu, hv, hcut_eq,
    hfeas1, hfeas2, hcardY, htheta, hcomb, hopt_val, rfl, hcut1Opt, hcut2Opt,
    fun theta' x' y' ↦ ⟨mDompSB1Feasible_iff_mDompSB2Feasible hc lam theta' x' y',
      hmin theta' x' y'⟩⟩

end Papers.arxiv_2602_15151
