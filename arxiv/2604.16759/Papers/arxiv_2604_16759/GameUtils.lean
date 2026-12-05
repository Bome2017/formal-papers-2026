module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Muxi Li, "A Weak Solution of
   Inverse Treblecross", arXiv:2604.16759, https://arxiv.org/abs/2604.16759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_16759.Defs

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Combinatorial Game Equivalence, Grundy Transfer, and Separation Utilities

This module builds the Conway-equivalence, Sprague–Grundy, and board-separation toolkit used
across all reduction and strategy proofs in *A Weak Solution of Inverse Treblecross*
(`arXiv:2604.16759v2`):

1. **Sprague–Grundy transfer**: `sgValue_eq_of_equiv`, `sgValue_eq_xor_of_equiv_add`,
   `sgValue_eq_zero_of_equiv_zero`, `equiv_of_sgValue_eq`, `sumGame` (finite disjunctive sums of
   boards) and parity isomorphism (`grundy_sumGame_of_parity`).
2. **Option matching and terminal positions**: `IsOptionSymmetric`, `equiv_of_option_matching`,
   `equiv_zero_of_isEmpty`, `sgValue_eq_zero_of_isEmpty`, `isEmpty_legalMove_of_hasThreeInARow`,
   and structural `PGame.Relabelling` builders `treblecrossSumRelabellingMk`,
   `relabelling_of_moveEquiv`, `relabelling_add_of_moveEquiv_valid`.
3. **List-slice and `HasThreeInARow` separation lemmas**: index/slice helpers and
   three-in-a-row separation equivalences for all reduction patterns (`X1X`, `XX1`, `1XX1`, `X1XX`,
   `X2X`, `X4X`).

## Main declarations

- `Papers.«arxiv-2604.16759».sgValue_eq_of_equiv`,
  `Papers.«arxiv-2604.16759».sgValue_eq_xor_of_equiv_add`,
  `Papers.«arxiv-2604.16759».sgValue_eq_zero_of_equiv_zero`,
  `Papers.«arxiv-2604.16759».equiv_of_sgValue_eq`: Sprague–Grundy and Conway equivalence bridges.
- `Papers.«arxiv-2604.16759».sumGame`: disjunctive sum of a list of boards.
- `Papers.«arxiv-2604.16759».IsOptionSymmetric`,
  `Papers.«arxiv-2604.16759».equiv_of_option_matching`,
  `Papers.«arxiv-2604.16759».relabelling_of_moveEquiv`,
  `Papers.«arxiv-2604.16759».relabelling_add_of_moveEquiv_valid`: equivalence and relabelling tools.
- `Papers.«arxiv-2604.16759».hasThreeInARow_X1X_append`,
  `Papers.«arxiv-2604.16759».hasThreeInARow_append_X1X_append`,
  `Papers.«arxiv-2604.16759».hasThreeInARow_XX1_append`,
  `Papers.«arxiv-2604.16759».hasThreeInARow_append_1XX1_append`,
  `Papers.«arxiv-2604.16759».hasThreeInARow_X1XX_append`,
  `Papers.«arxiv-2604.16759».hasThreeInARow_X2X_append`,
  `Papers.«arxiv-2604.16759».hasThreeInARow_append_X4X_append`: separation lemmas.

## Source correspondence

- `note.tex` (Section 2), `reduce.tex` (Section 3), and `mainthm.tex` (Section 4, Equation
  `eq:isomorphism`).
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Sprague–Grundy Transfer and Finite Disjunctive Sums -/

/-- Conway-equivalent boards have equal Sprague–Grundy values. -/
theorem sgValue_eq_of_equiv {w v : Board}
    (h : (treblecrossGame w).Equiv (treblecrossGame v)) : sgValue w = sgValue v := by
  have hg := PGame.IsImpartial.equiv_iff_grundy_eq.mp h
  rw [← natCast_sgValue, ← natCast_sgValue, Nat.cast_inj] at hg
  exact hg

/-- Boards with equal Sprague–Grundy values are Conway-equivalent. -/
theorem equiv_of_sgValue_eq {w v : Board} (h : sgValue w = sgValue v) :
    (treblecrossGame w).Equiv (treblecrossGame v) := by
  rw [PGame.IsImpartial.equiv_iff_grundy_eq, ← natCast_sgValue, ← natCast_sgValue, h]

/-- If `[w]` is Conway-equivalent to `[u] \oplus [v]`, then $\mathcal{G}([w]) = \mathcal{G}([u])
\oplus \mathcal{G}([v])$. -/
theorem sgValue_eq_xor_of_equiv_add {w u v : Board}
    (h : (treblecrossGame w).Equiv (treblecrossGame u + treblecrossGame v)) :
    sgValue w = sgValue u ^^^ sgValue v := by
  have hg := PGame.IsImpartial.equiv_iff_grundy_eq.mp h
  rw [PGame.IsImpartial.grundy_add_of_natCast (natCast_sgValue u).symm
      (natCast_sgValue v).symm, ← natCast_sgValue, Nat.cast_inj] at hg
  exact hg

/-- If `[w]` is Conway-equivalent to `0`, then $\mathcal{G}([w]) = 0$. -/
theorem sgValue_eq_zero_of_equiv_zero {w : Board}
    (h : (treblecrossGame w).Equiv 0) : sgValue w = 0 := by
  have hg := PGame.IsImpartial.equiv_iff_grundy_eq.mp h
  rw [PGame.grundy_zero, ← natCast_sgValue, ← Nat.cast_zero (R := Ordinal.{0}),
    Nat.cast_inj] at hg
  exact hg

/-- Characterization of `sgValue w = 0` via Conway equivalence to `0`. -/
theorem sgValue_eq_zero_iff_equiv_zero (w : Board) :
    sgValue w = 0 ↔ (treblecrossGame w).Equiv 0 := by
  rw [PGame.IsImpartial.equiv_zero_iff_grundy_eq_zero, ← natCast_sgValue,
    ← Nat.cast_zero (R := Ordinal.{0}), Nat.cast_inj]

/-- Finite disjunctive sum $\bigoplus_j [v_j]$ of a list of boards. -/
@[expose] noncomputable def sumGame (vs : List Board) : PGame.{0} :=
  vs.foldr (fun w acc ↦ treblecrossGame w + acc) 0

@[simp]
theorem sumGame_nil : sumGame [] = 0 := rfl

@[simp]
theorem sumGame_cons (w : Board) (vs : List Board) :
    sumGame (w :: vs) = treblecrossGame w + sumGame vs := rfl

/-- Every finite disjunctive sum of boards is an impartial pre-game. -/
instance instIsImpartialSumGame (vs : List Board) : PGame.IsImpartial (sumGame vs) := by
  induction vs with
  | nil => rw [sumGame_nil]; infer_instance
  | cons w ws ih =>
    rw [sumGame_cons]
    exact PGame.instIsImpartialAdd _ _

/-- Every finite disjunctive sum of boards is a short pre-game. -/
instance instIsShortSumGame (vs : List Board) : PGame.IsShort (sumGame vs) := by
  induction vs with
  | nil => rw [sumGame_nil]; infer_instance
  | cons w ws ih =>
    rw [sumGame_cons]
    exact PGame.instIsShortAdd _ _

/-- Any single board `[w]` is Conway-equivalent to `sumGame [w]`. -/
theorem equiv_sumGame_singleton (w : Board) :
    (treblecrossGame w).Equiv (sumGame [w]) := by
  rw [sumGame_cons, sumGame_nil]
  exact (PGame.add_zero_equiv (treblecrossGame w)).symm

/-- A two-board sum `[u] + [v]` is Conway-equivalent to `sumGame [u, v]`. -/
theorem add_equiv_sumGame_pair (u v : Board) :
    (treblecrossGame u + treblecrossGame v).Equiv (sumGame [u, v]) := by
  rw [sumGame_cons, sumGame_cons, sumGame_nil]
  exact (PGame.Equiv.refl (treblecrossGame u)).add_congr
    (PGame.add_zero_equiv (treblecrossGame v)).symm

/-- Parity isomorphism (`eq:isomorphism`, `mainthm.tex`): if every `v_j` has Sprague–Grundy
value `(1 - s_j)/2` with `s_j ∈ {1, -1}`, then `sumGame` has Grundy value `(1 - ∏ s_j)/2`. -/
theorem grundy_sumGame_of_parity (ps : List (ℤ × Board))
    (hp : ∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ sgValue p.2 = if p.1 = 1 then 0 else 1) :
    (sumGame (ps.map Prod.snd)).grundy =
      (((if (ps.map Prod.fst).prod = 1 then 0 else 1 : ℕ) : Ordinal.{0})) := by
  induction ps with
  | nil => simp [PGame.grundy_zero]
  | cons p ps ih =>
    have hp0 := hp p (by simp)
    have hrest := ih (fun q hq ↦ hp q (by simp [hq]))
    simp only [List.map_cons, sumGame_cons, List.prod_cons]
    rw [PGame.IsImpartial.grundy_add_of_natCast (natCast_sgValue p.2).symm hrest,
      Nat.cast_inj, hp0.2]
    have hprod : (ps.map Prod.fst).prod = 1 ∨ (ps.map Prod.fst).prod = -1 := by
      have hps : ∀ q ∈ ps, (q.1 = 1 ∨ q.1 = -1) ∧ sgValue q.2 = if q.1 = 1 then 0 else 1 :=
        fun q hq ↦ hp q (by simp [hq])
      clear hrest ih hp
      induction ps with
      | nil => exact Or.inl rfl
      | cons q qs iqs =>
        have hq := hps q (by simp)
        have hqs := iqs (fun r hr ↦ hps r (by simp [hr]))
        simp only [List.map_cons, List.prod_cons]
        rcases hq.1 with hq1 | hq1 <;> rcases hqs with hqs1 | hqs1 <;> simp [hq1, hqs1]
    rcases hp0.1 with h1 | h1 <;> rcases hprod with h2 | h2 <;> simp [h1, h2]

/-- If `w` has no move with `sgValue = 0`, then `sgValue w = 0`. -/
theorem sgValue_eq_zero_of_forall_step {w : Board}
    (h : ∀ m : LegalMove w, sgValue (w.set m.1 true) ≠ 0) :
    sgValue w = 0 := by
  rw [sgValue_eq_zero_iff_equiv_zero,
    PGame.IsImpartial.equiv_zero_iff_forall_moveLeft_fuzzy_zero]
  rw [treblecrossGame_def]
  intro m
  change (treblecrossGame (w.set m.1 true)).Fuzzy 0
  rw [← PGame.IsImpartial.not_equiv_zero_iff_fuzzy_zero, ← sgValue_eq_zero_iff_equiv_zero]
  exact h m

/-- If every move from `w` has `sgValue ≠ 1` and some move has `sgValue = 0`, then `sgValue w = 1`.
-/
theorem sgValue_eq_one_of_steps {w : Board}
    (hne : ∀ m : LegalMove w, sgValue (w.set m.1 true) ≠ 1)
    (hex : ∃ m : LegalMove w, sgValue (w.set m.1 true) = 0) :
    sgValue w = 1 := by
  have hg : (treblecrossGame w).grundy = (1 : Ordinal.{0}) := by
    rw [treblecrossGame_def, PGame.grundy_mk, Ordinal.mex_eq_iff]
    constructor
    · rintro ⟨m, hm⟩
      apply hne m
      have hm' : (treblecrossGame (w.set m.1 true)).grundy = ((1 : ℕ) : Ordinal.{0}) := by
        simpa using hm
      rw [← natCast_sgValue, Nat.cast_inj] at hm'
      exact hm'
    · intro b hb
      have hb0 : b = 0 := by
        have hlt : b < Order.succ (0 : Ordinal.{0}) := by
          simpa [Order.succ_eq_add_one] using hb
        exact le_zero_iff.mp (Order.lt_succ_iff.mp hlt)
      subst hb0
      rcases hex with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      change (treblecrossGame (w.set m.1 true)).grundy = 0
      rw [← natCast_sgValue, hm, Nat.cast_zero]
  rw [← natCast_sgValue, ← Nat.cast_one (R := Ordinal.{0}), Nat.cast_inj] at hg
  exact hg

/-- A board with a move to a board of `sgValue = s` cannot itself have `sgValue = s`. -/
theorem sgValue_ne_of_step {w : Board} {m : LegalMove w} {s : ℕ}
    (hs : sgValue (w.set m.1 true) = s) : sgValue w ≠ s := by
  intro heq
  have hneq := PGame.grundy_moveLeft_ne (PGame.mk (LegalMove w) (LegalMove w)
    (fun x ↦ treblecrossGame (w.set x.1 true))
    (fun x ↦ treblecrossGame (w.set x.1 true))) m
  change (treblecrossGame (w.set m.1 true)).grundy ≠
    (PGame.mk (LegalMove w) (LegalMove w)
      (fun x ↦ treblecrossGame (w.set x.1 true))
      (fun x ↦ treblecrossGame (w.set x.1 true))).grundy at hneq
  rw [← treblecrossGame_def w] at hneq
  rw [← natCast_sgValue, ← natCast_sgValue, hs, heq] at hneq
  exact hneq rfl

/-! ### 2. Option Matching, Terminal Positions, and Relabelling Builders -/

/-- Left and Right options of `x` match up to Conway equivalence. -/
def IsOptionSymmetric (x : PGame.{0}) : Prop :=
  (∀ i : x.LeftMoves, ∃ j : x.RightMoves, (x.moveRight j).Equiv (x.moveLeft i)) ∧
  (∀ j : x.RightMoves, ∃ i : x.LeftMoves, (x.moveRight j).Equiv (x.moveLeft i))

/-- Every Inverse Treblecross game tree has symmetric Left and Right options. -/
theorem isOptionSymmetric_treblecrossGame (w : Board) :
    IsOptionSymmetric (treblecrossGame w) := by
  rw [treblecrossGame_def]
  exact ⟨fun i ↦ ⟨i, PGame.Equiv.refl _⟩, fun j ↦ ⟨j, PGame.Equiv.refl _⟩⟩

/-- Disjunctive sum preserves option symmetry. -/
theorem isOptionSymmetric_add {x y : PGame.{0}}
    (hx : IsOptionSymmetric x) (hy : IsOptionSymmetric y) :
    IsOptionSymmetric (x + y) := by
  constructor
  · intro k
    obtain ⟨s, rfl⟩ := PGame.toLeftMovesAdd.symm.surjective k
    rcases s with i | i'
    · obtain ⟨j, hj⟩ := hx.1 i
      refine ⟨PGame.toRightMovesAdd.symm (Sum.inl j), ?_⟩
      rw [PGame.add_moveLeft_inl, PGame.add_moveRight_inl]
      exact hj.add_congr (PGame.Equiv.refl y)
    · obtain ⟨j', hj'⟩ := hy.1 i'
      refine ⟨PGame.toRightMovesAdd.symm (Sum.inr j'), ?_⟩
      rw [PGame.add_moveLeft_inr, PGame.add_moveRight_inr]
      exact (PGame.Equiv.refl x).add_congr hj'
  · intro k
    obtain ⟨s, rfl⟩ := PGame.toRightMovesAdd.symm.surjective k
    rcases s with j | j'
    · obtain ⟨i, hi⟩ := hx.2 j
      refine ⟨PGame.toLeftMovesAdd.symm (Sum.inl i), ?_⟩
      rw [PGame.add_moveLeft_inl, PGame.add_moveRight_inl]
      exact hi.add_congr (PGame.Equiv.refl y)
    · obtain ⟨i', hi'⟩ := hy.2 j'
      refine ⟨PGame.toLeftMovesAdd.symm (Sum.inr i'), ?_⟩
      rw [PGame.add_moveLeft_inr, PGame.add_moveRight_inr]
      exact (PGame.Equiv.refl x).add_congr hi'

/-- Option-matching criterion for Conway equivalence on option-symmetric pre-games. -/
theorem equiv_of_option_matching {x y : PGame.{0}}
    (hx : IsOptionSymmetric x) (hy : IsOptionSymmetric y)
    (hxy : ∀ i : x.LeftMoves, ∃ i' : y.LeftMoves, (x.moveLeft i).Equiv (y.moveLeft i'))
    (hyx : ∀ i' : y.LeftMoves, ∃ i : x.LeftMoves, (y.moveLeft i').Equiv (x.moveLeft i)) :
    x.Equiv y := by
  refine PGame.equiv_iff_le_and_ge.mpr ⟨?_, ?_⟩
  · refine PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_)
    · obtain ⟨i', hi'⟩ := hxy i
      exact PGame.lf_of_le_moveLeft hi'.le
    · obtain ⟨i', hi'⟩ := hy.2 j
      obtain ⟨i, hi⟩ := hyx i'
      obtain ⟨j', hj'⟩ := hx.1 i
      exact PGame.lf_of_moveRight_le (hj'.trans (hi'.trans hi).symm).le
  · refine PGame.le_of_forall_lf (fun i' ↦ ?_) (fun j ↦ ?_)
    · obtain ⟨i, hi⟩ := hyx i'
      exact PGame.lf_of_le_moveLeft hi.le
    · obtain ⟨i, hi⟩ := hx.2 j
      obtain ⟨i', hi'⟩ := hxy i
      obtain ⟨j', hj'⟩ := hy.1 i'
      exact PGame.lf_of_moveRight_le (hj'.trans (hi.trans hi').symm).le

/-- Any board with no legal moves is Conway-equivalent to `0`. -/
theorem equiv_zero_of_isEmpty {w : Board} (h : IsEmpty (LegalMove w)) :
    (treblecrossGame w).Equiv 0 := by
  rw [PGame.IsImpartial.equiv_zero_iff_forall_moveLeft_fuzzy_zero, treblecrossGame_def]
  intro i
  exact False.elim (h.false i)

/-- Any board with no legal moves has Sprague–Grundy value `0`. -/
theorem sgValue_eq_zero_of_isEmpty {w : Board} (h : IsEmpty (LegalMove w)) :
    sgValue w = 0 :=
  sgValue_eq_zero_of_equiv_zero (equiv_zero_of_isEmpty h)

/-- A board containing three-in-a-row has no legal moves. -/
theorem isEmpty_legalMove_of_hasThreeInARow {w : Board} (h3 : HasThreeInARow w) :
    IsEmpty (LegalMove w) := by
  refine ⟨fun m ↦ legalMove_not_hasThreeInARow m ?_⟩
  rw [hasThreeInARow_iff] at h3 ⊢
  rcases h3 with ⟨i, hi, h0, h1, h2⟩
  refine ⟨i, by simpa using hi, ?_, ?_, ?_⟩
  · simp only [List.getElem_set]; split_ifs <;> simp [h0]
  · simp only [List.getElem_set]; split_ifs <;> simp [h1]
  · simp only [List.getElem_set]; split_ifs <;> simp [h2]

private noncomputable def relabellingOfEq {x₁ x₂ y₁ y₂ : PGame.{0}}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (r : PGame.Relabelling x₂ y₂) : PGame.Relabelling x₁ y₁ :=
  hx ▸ hy ▸ r

private noncomputable def mkBoardGame (w : Board) : PGame.{0} :=
  PGame.mk (LegalMove w) (LegalMove w)
    (fun m ↦ treblecrossGame (w.set m.1 true))
    (fun m ↦ treblecrossGame (w.set m.1 true))

private theorem treblecrossGame_eq_mkBoardGame (w : Board) :
    treblecrossGame w = mkBoardGame w :=
  treblecrossGame_def w

private noncomputable def mkBoardLeftEquiv (w : Board) : (mkBoardGame w).LeftMoves ≃ LegalMove w :=
  Equiv.refl (LegalMove w)

private noncomputable def mkBoardRightEquiv (w : Board) :
    (mkBoardGame w).RightMoves ≃ LegalMove w :=
  Equiv.refl (LegalMove w)

private noncomputable def mkBoardAddLeftEquiv (u v : Board) :
    (mkBoardGame u + mkBoardGame v).LeftMoves ≃ LegalMove u ⊕ LegalMove v :=
  PGame.toLeftMovesAdd

private noncomputable def mkBoardAddRightEquiv (u v : Board) :
    (mkBoardGame u + mkBoardGame v).RightMoves ≃ LegalMove u ⊕ LegalMove v :=
  PGame.toRightMovesAdd

private theorem mkBoardAdd_moveLeft_inl {u v : Board} (m₁ : LegalMove u) :
    (mkBoardGame u + mkBoardGame v).moveLeft ((mkBoardAddLeftEquiv u v).symm (Sum.inl m₁)) =
      treblecrossGame (u.set m₁.1 true) + treblecrossGame v := by
  let a : (mkBoardGame u).LeftMoves := (mkBoardLeftEquiv u).symm m₁
  have h : (mkBoardAddLeftEquiv u v).symm (Sum.inl m₁) =
      (PGame.toLeftMovesAdd (x := mkBoardGame u) (y := mkBoardGame v)).symm (Sum.inl a) := rfl
  rw [h, PGame.add_moveLeft_inl, treblecrossGame_eq_mkBoardGame v]
  rfl

private theorem mkBoardAdd_moveLeft_inr {u v : Board} (m₂ : LegalMove v) :
    (mkBoardGame u + mkBoardGame v).moveLeft ((mkBoardAddLeftEquiv u v).symm (Sum.inr m₂)) =
      treblecrossGame u + treblecrossGame (v.set m₂.1 true) := by
  let b : (mkBoardGame v).LeftMoves := (mkBoardLeftEquiv v).symm m₂
  have h : (mkBoardAddLeftEquiv u v).symm (Sum.inr m₂) =
      (PGame.toLeftMovesAdd (x := mkBoardGame u) (y := mkBoardGame v)).symm (Sum.inr b) := rfl
  rw [h, PGame.add_moveLeft_inr, treblecrossGame_eq_mkBoardGame u]
  rfl

private theorem mkBoardAdd_moveRight_inl {u v : Board} (m₁ : LegalMove u) :
    (mkBoardGame u + mkBoardGame v).moveRight ((mkBoardAddRightEquiv u v).symm (Sum.inl m₁)) =
      treblecrossGame (u.set m₁.1 true) + treblecrossGame v := by
  let a : (mkBoardGame u).RightMoves := (mkBoardRightEquiv u).symm m₁
  have h : (mkBoardAddRightEquiv u v).symm (Sum.inl m₁) =
      (PGame.toRightMovesAdd (x := mkBoardGame u) (y := mkBoardGame v)).symm (Sum.inl a) := rfl
  rw [h, PGame.add_moveRight_inl, treblecrossGame_eq_mkBoardGame v]
  rfl

private theorem mkBoardAdd_moveRight_inr {u v : Board} (m₂ : LegalMove v) :
    (mkBoardGame u + mkBoardGame v).moveRight ((mkBoardAddRightEquiv u v).symm (Sum.inr m₂)) =
      treblecrossGame u + treblecrossGame (v.set m₂.1 true) := by
  let b : (mkBoardGame v).RightMoves := (mkBoardRightEquiv v).symm m₂
  have h : (mkBoardAddRightEquiv u v).symm (Sum.inr m₂) =
      (PGame.toRightMovesAdd (x := mkBoardGame u) (y := mkBoardGame v)).symm (Sum.inr b) := rfl
  rw [h, PGame.add_moveRight_inr, treblecrossGame_eq_mkBoardGame u]
  rfl

/-- Helper to build `PGame.Relabelling` into a disjunctive sum
`treblecrossGame u + treblecrossGame v`. -/
noncomputable def treblecrossSumRelabellingMk {w u v : Board}
    (e : LegalMove w ≃ LegalMove u ⊕ LegalMove v)
    (hL : ∀ (m : LegalMove w) (m₁ : LegalMove u), e m = Sum.inl m₁ →
      PGame.Relabelling (treblecrossGame (w.set m.1 true))
        (treblecrossGame (u.set m₁.1 true) + treblecrossGame v))
    (hR : ∀ (m : LegalMove w) (m₂ : LegalMove v), e m = Sum.inr m₂ →
      PGame.Relabelling (treblecrossGame (w.set m.1 true))
        (treblecrossGame u + treblecrossGame (v.set m₂.1 true))) :
    PGame.Relabelling (treblecrossGame w) (treblecrossGame u + treblecrossGame v) := by
  rw [treblecrossGame_eq_mkBoardGame w, treblecrossGame_eq_mkBoardGame u,
    treblecrossGame_eq_mkBoardGame v]
  let eL : (mkBoardGame w).LeftMoves ≃ (mkBoardGame u + mkBoardGame v).LeftMoves :=
    (mkBoardLeftEquiv w).trans (e.trans (mkBoardAddLeftEquiv u v).symm)
  let eR : (mkBoardGame w).RightMoves ≃ (mkBoardGame u + mkBoardGame v).RightMoves :=
    (mkBoardRightEquiv w).trans (e.trans (mkBoardAddRightEquiv u v).symm)
  refine PGame.Relabelling.mk eL eR (fun m ↦ ?_) (fun j ↦ ?_)
  · let m' : LegalMove w := mkBoardLeftEquiv w m
    have hmL : (mkBoardGame w).moveLeft m = treblecrossGame (w.set m'.1 true) := rfl
    rw [hmL]
    rcases hem : e m' with m₁ | m₂
    · have heL : eL m = (mkBoardAddLeftEquiv u v).symm (Sum.inl m₁) := by
        simp [eL, m', hem]
      rw [heL, mkBoardAdd_moveLeft_inl]
      exact hL m' m₁ hem
    · have heL : eL m = (mkBoardAddLeftEquiv u v).symm (Sum.inr m₂) := by
        simp [eL, m', hem]
      rw [heL, mkBoardAdd_moveLeft_inr]
      exact hR m' m₂ hem
  · rcases hs : mkBoardAddRightEquiv u v j with m₁ | m₂
    · have hj : j = (mkBoardAddRightEquiv u v).symm (Sum.inl m₁) :=
        (Equiv.eq_symm_apply _).mpr hs
      have hsymm : eR.symm j = (mkBoardRightEquiv w).symm (e.symm (Sum.inl m₁)) := by
        simp [eR, hs]
      have hmR : (mkBoardGame w).moveRight (eR.symm j) =
          treblecrossGame (w.set (e.symm (Sum.inl m₁)).1 true) := by
        rw [hsymm]; rfl
      rw [hmR, hj, mkBoardAdd_moveRight_inl]
      exact hL _ m₁ (e.apply_symm_apply _)
    · have hj : j = (mkBoardAddRightEquiv u v).symm (Sum.inr m₂) :=
        (Equiv.eq_symm_apply _).mpr hs
      have hsymm : eR.symm j = (mkBoardRightEquiv w).symm (e.symm (Sum.inr m₂)) := by
        simp [eR, hs]
      have hmR : (mkBoardGame w).moveRight (eR.symm j) =
          treblecrossGame (w.set (e.symm (Sum.inr m₂)).1 true) := by
        rw [hsymm]; rfl
      rw [hmR, hj, mkBoardAdd_moveRight_inr]
      exact hR _ m₂ (e.apply_symm_apply _)

/-- General structural `Relabelling` builder for unary board reductions `f w ≃ᵣ g w`. -/
noncomputable def relabelling_of_moveEquiv (f g : Board → Board)
    (e : ∀ w, LegalMove (f w) ≃ LegalMove (g w))
    (hstep : ∀ w (m : LegalMove (f w)),
      ∃ w', emptyCount (f w') < emptyCount (f w) ∧
        (f w).set m.1 true = f w' ∧ (g w).set (e w m).1 true = g w')
    (w : Board) :
    PGame.Relabelling (treblecrossGame (f w)) (treblecrossGame (g w)) :=
  WellFounded.fix (C := fun b ↦ PGame.Relabelling (treblecrossGame (f b)) (treblecrossGame (g b)))
    (InvImage.wf (fun b ↦ emptyCount (f b)) wellFounded_lt)
    (fun b ih ↦ by
      rw [treblecrossGame_def (f b), treblecrossGame_def (g b)]
      refine PGame.Relabelling.mk (e b) (e b) (fun m ↦ ?_) (fun m ↦ ?_)
      · let m' : LegalMove (f b) := m
        let b' := Classical.choose (hstep b m')
        obtain ⟨hlt, hf, hg⟩ := Classical.choose_spec (hstep b m')
        exact relabellingOfEq (congrArg treblecrossGame hf) (congrArg treblecrossGame hg)
          (ih b' hlt)
      · let m' : LegalMove (g b) := m
        let b' := Classical.choose (hstep b ((e b).symm m'))
        obtain ⟨hlt, hf, hg⟩ := Classical.choose_spec (hstep b ((e b).symm m'))
        have hg' : (g b).set m'.1 true = g b' :=
          Eq.trans (congrArg (fun x : LegalMove (g b) ↦ (g b).set x.1 true)
            ((e b).apply_symm_apply m').symm) hg
        exact relabellingOfEq (congrArg treblecrossGame hf) (congrArg treblecrossGame hg')
          (ih b' hlt)) w

/-- General structural `Relabelling` builder for binary splitting reductions on valid boards
`f w v ≃ᵣ g₁ w + g₂ v`. -/
noncomputable def relabelling_add_of_moveEquiv_valid
    (f : Board → Board → Board) (g₁ g₂ : Board → Board)
    (e : ∀ w v, IsValidBoard (f w v) → LegalMove (f w v) ≃ LegalMove (g₁ w) ⊕ LegalMove (g₂ v))
    (hstepL : ∀ w v (hv : IsValidBoard (f w v)) (m : LegalMove (f w v)) (m₁ : LegalMove (g₁ w)),
      e w v hv m = Sum.inl m₁ →
        ∃ w', IsValidBoard (f w' v) ∧ emptyCount (f w' v) < emptyCount (f w v) ∧
          (f w v).set m.1 true = f w' v ∧ (g₁ w).set m₁.1 true = g₁ w')
    (hstepR : ∀ w v (hv : IsValidBoard (f w v)) (m : LegalMove (f w v)) (m₂ : LegalMove (g₂ v)),
      e w v hv m = Sum.inr m₂ →
        ∃ v', IsValidBoard (f w v') ∧ emptyCount (f w v') < emptyCount (f w v) ∧
          (f w v).set m.1 true = f w v' ∧ (g₂ v).set m₂.1 true = g₂ v')
    {w v : Board} (hv : IsValidBoard (f w v)) :
    PGame.Relabelling (treblecrossGame (f w v)) (treblecrossGame (g₁ w) + treblecrossGame (g₂ v)) :=
  WellFounded.fix (C := fun p : Board × Board ↦ IsValidBoard (f p.1 p.2) →
      PGame.Relabelling (treblecrossGame (f p.1 p.2))
        (treblecrossGame (g₁ p.1) + treblecrossGame (g₂ p.2)))
    (InvImage.wf (fun p : Board × Board ↦ emptyCount (f p.1 p.2)) wellFounded_lt)
    (fun p ih hp ↦
      treblecrossSumRelabellingMk (e p.1 p.2 hp)
        (fun m m₁ hem ↦ by
          let a' := Classical.choose (hstepL p.1 p.2 hp m m₁ hem)
          obtain ⟨hp', hlt, hf, hg⟩ := Classical.choose_spec (hstepL p.1 p.2 hp m m₁ hem)
          exact relabellingOfEq (congrArg treblecrossGame hf)
            (congrArg (· + treblecrossGame (g₂ p.2)) (congrArg treblecrossGame hg))
            (ih (a', p.2) hlt hp'))
        (fun m m₂ hem ↦ by
          let b' := Classical.choose (hstepR p.1 p.2 hp m m₂ hem)
          obtain ⟨hp', hlt, hf, hg⟩ := Classical.choose_spec (hstepR p.1 p.2 hp m m₂ hem)
          exact relabellingOfEq (congrArg treblecrossGame hf)
            (congrArg (treblecrossGame (g₁ p.1) + ·) (congrArg treblecrossGame hg))
            (ih (p.1, b') hlt hp'))) (w, v) hv

/-! ### 3. List-Slice and `HasThreeInARow` Separation Lemmas -/

/-- Element lookup in the right suffix of `w ++ mid ++ v`. -/
theorem getElem_append_mid_right {w mid v : Board} {i : ℕ}
    (hi : i < (w ++ mid ++ v).length) (hge : w.length + mid.length ≤ i) :
    (w ++ mid ++ v)[i] = v[i - (w.length + mid.length)]'(by simp at hi; omega) := by
  have hw : w.length ≤ i := by omega
  have hm : mid.length ≤ i - w.length := by omega
  have h1 : (w ++ mid ++ v)[i] = (mid ++ v)[i - w.length]'(by simp at hi ⊢; omega) := by
    simp only [List.append_assoc]
    exact List.getElem_append_right hw
  rw [h1, List.getElem_append_right hm]
  congr 1; omega

/-- Element update in the right suffix of `w ++ mid ++ v`. -/
theorem set_append_mid_right (w mid v : Board) (i : ℕ)
    (hge : w.length + mid.length ≤ i) (b : Bool) :
    (w ++ mid ++ v).set i b = w ++ mid ++ v.set (i - (w.length + mid.length)) b := by
  simp only [List.append_assoc, List.set_append,
    show ¬(i < w.length) by omega, ↓reduceIte,
    show ¬(i - w.length < mid.length) by omega]
  exact congrArg (fun k ↦ w ++ (mid ++ v.set k b)) (by omega)

/-- Element lookup inside the middle segment of `w ++ mid ++ v`. -/
theorem getElem_append_mid_at {w mid v : Board} {k : ℕ} (hk : k < mid.length) :
    (w ++ mid ++ v)[w.length + k]'(by simp; omega) = mid[k] := by
  have hw : w.length ≤ w.length + k := by omega
  have hk' : w.length + k - w.length < mid.length := by omega
  have h1 : (w ++ mid ++ v)[w.length + k]'(by simp; omega) =
      (mid ++ v)[w.length + k - w.length]'(by simp; omega) := by
    simp only [List.append_assoc]
    exact List.getElem_append_right hw
  rw [h1, List.getElem_append_left hk']
  congr 1; omega

/-- `HasThreeInARow` across `[X 1 X w]` vs `[X w]`. -/
theorem hasThreeInARow_X1X_append (w : Board) :
    HasThreeInARow ([true, false, true] ++ w) ↔ HasThreeInARow ([true] ++ w) := by
  rw [hasThreeInARow_iff, hasThreeInARow_iff]
  constructor
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | _ | i'
    · simp at h1
    · simp at h0
    · refine ⟨i', by simp at hi ⊢; omega, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simpa using h2
  · rintro ⟨i, hi, h0, h1, h2⟩
    refine ⟨i + 2, by simp at hi ⊢; omega, ?_, ?_, ?_⟩
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- `HasThreeInARow` across `[w X 1 X v]` vs `[w X] ∨ [X v]`. -/
theorem hasThreeInARow_append_X1X_append (w v : Board) :
    HasThreeInARow (w ++ [true, false, true] ++ v) ↔
      HasThreeInARow (w ++ [true]) ∨ HasThreeInARow ([true] ++ v) := by
  simp only [hasThreeInARow_def, HasKInARow]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hleft : i + 2 ≤ w.length
    · refine Or.inl ⟨i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      by_cases hij : i + j < w.length
      · rw [List.append_assoc, List.getElem?_append_left hij] at h'
        rw [List.getElem?_append_left hij]
        exact h'
      · have heq : i + j = w.length := by omega
        rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
        rw [List.getElem?_append_right (by omega)]
        simp [heq] at h' ⊢
    · have hge : w.length + 2 ≤ i := by
        by_contra hlt
        have hcase : i + 1 = w.length ∨ i = w.length ∨ i = w.length + 1 := by omega
        rcases hcase with h0 | h0 | h0
        · have h' := h 2 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 2 - w.length = 1 := by omega
          rw [hsub] at h'; simp at h'
        · have h' := h 1 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 1 - w.length = 1 := by omega
          rw [hsub] at h'; simp at h'
        · have h' := h 0 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 0 - w.length = 1 := by omega
          rw [hsub] at h'; simp at h'
      refine Or.inr ⟨i - (w.length + 2), by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
      have hsub : i + j - w.length = (i - (w.length + 2) + j) + 2 := by omega
      rw [hsub] at h'
      simpa using h'
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      refine ⟨i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      by_cases hij : i + j < w.length
      · rw [List.append_assoc, List.getElem?_append_left hij]
        rw [List.getElem?_append_left hij] at h'
        exact h'
      · have heq : i + j = w.length := by omega
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)] at h'
        simp [heq] at h' ⊢
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      refine ⟨w.length + 2 + i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      have hsub : w.length + 2 + i + j - w.length = (i + j) + 2 := by omega
      rw [hsub]
      simpa using h'

/-- `HasThreeInARow` across `[X X 1 w]` vs `[w]`. -/
theorem hasThreeInARow_XX1_append (w : Board) :
    HasThreeInARow ([true, true, false] ++ w) ↔ HasThreeInARow w := by
  rw [hasThreeInARow_iff, hasThreeInARow_iff]
  constructor
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | _ | _ | i'
    · simp at h2
    · simp at h1
    · simp at h0
    · refine ⟨i', by simp at hi ⊢; omega, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simpa using h2
  · rintro ⟨i, hi, h0, h1, h2⟩
    refine ⟨i + 3, by simp at hi ⊢; omega, ?_, ?_, ?_⟩
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- `HasThreeInARow` across `[w 1 X X 1 v]` vs `[w] ∨ [v]`. -/
theorem hasThreeInARow_append_1XX1_append (w v : Board) :
    HasThreeInARow (w ++ [false, true, true, false] ++ v) ↔
      HasThreeInARow w ∨ HasThreeInARow v := by
  simp only [hasThreeInARow_def, HasKInARow]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hleft : i + 3 ≤ w.length
    · refine Or.inl ⟨i, hleft, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_left (by omega)] at h'
      exact h'
    · have hge : w.length + 4 ≤ i := by
        by_contra hlt
        have hcase : i + 2 = w.length ∨ i + 1 = w.length ∨ i = w.length ∨
            i = w.length + 1 ∨ i = w.length + 2 ∨ i = w.length + 3 := by omega
        rcases hcase with h0 | h0 | h0 | h0 | h0 | h0
        · have h' := h 2 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 2 - w.length = 0 := by omega
          rw [hsub] at h'; simp at h'
        · have h' := h 1 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 1 - w.length = 0 := by omega
          rw [hsub] at h'; simp at h'
        · have h' := h 0 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 0 - w.length = 0 := by omega
          rw [hsub] at h'; simp at h'
        · have h' := h 2 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 2 - w.length = 3 := by omega
          rw [hsub] at h'; simp at h'
        · have h' := h 1 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 1 - w.length = 3 := by omega
          rw [hsub] at h'; simp at h'
        · have h' := h 0 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          have hsub : i + 0 - w.length = 3 := by omega
          rw [hsub] at h'; simp at h'
      refine Or.inr ⟨i - (w.length + 4), by omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
      have hsub : i + j - w.length = (i - (w.length + 4) + j) + 4 := by omega
      rw [hsub] at h'
      simpa using h'
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · refine ⟨i, by simp; omega, fun j hj ↦ ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]
      exact h j hj
    · refine ⟨w.length + 4 + i, by simp; omega, fun j hj ↦ ?_⟩
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      have hsub : w.length + 4 + i + j - w.length = (i + j) + 4 := by omega
      rw [hsub]
      simpa using h j hj

/-- `HasThreeInARow` across `[X 1 X X w]` vs `[1 X X w]`. -/
theorem hasThreeInARow_X1XX_append (w : Board) :
    HasThreeInARow ([true, false, true, true] ++ w) ↔
      HasThreeInARow ([false, true, true] ++ w) := by
  rw [hasThreeInARow_iff, hasThreeInARow_iff]
  constructor
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | _ | i'
    · simp at h1
    · simp at h0
    · refine ⟨i' + 1, by simp at hi ⊢; omega, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simpa using h2
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | i'
    · simp at h0
    · refine ⟨i' + 2, by simp at hi ⊢; omega, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simpa using h2

/-- `HasThreeInARow` across `[X 2 X w]` vs `[2 X w]`. -/
theorem hasThreeInARow_X2X_append (w : Board) :
    HasThreeInARow ([true, false, false, true] ++ w) ↔
      HasThreeInARow ([false, false, true] ++ w) := by
  rw [hasThreeInARow_iff, hasThreeInARow_iff]
  constructor
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | _ | _ | i'
    · simp at h1
    · simp at h1
    · simp at h0
    · refine ⟨i' + 2, by simp at hi ⊢; omega, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simpa using h2
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | _ | i'
    · simp at h0
    · simp at h0
    · refine ⟨i' + 3, by simp at hi ⊢; omega, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simpa using h2

/-- `HasThreeInARow` across `[w X 4 X v]` vs `[w X 2] ∨ [2 X v]`. -/
theorem hasThreeInARow_append_X4X_append (w v : Board) :
    HasThreeInARow (w ++ [true, false, false, false, false, true] ++ v) ↔
      HasThreeInARow (w ++ [true, false, false]) ∨ HasThreeInARow ([false, false, true] ++ v) := by
  simp only [hasThreeInARow_def, HasKInARow]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hleft : i ≤ w.length
    · refine Or.inl ⟨i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      by_cases hij : i + j < w.length
      · rw [List.append_assoc, List.getElem?_append_left hij] at h'
        rw [List.getElem?_append_left hij]
        exact h'
      · rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
        rw [List.getElem?_append_right (by omega)]
        rcases show i + j - w.length = 0 ∨ i + j - w.length = 1 ∨ i + j - w.length = 2
            by omega with h0 | h0 | h0 <;> simp [h0] at h' ⊢
    · have hge : w.length + 3 ≤ i := by
        by_contra hlt
        have hcase : i = w.length + 1 ∨ i = w.length + 2 := by omega
        rcases hcase with rfl | rfl
        · have h' := h 0 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          simp [show w.length + 1 + 0 - w.length = 1 by omega] at h'
        · have h' := h 0 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          simp [show w.length + 2 + 0 - w.length = 2 by omega] at h'
      refine Or.inr ⟨i - (w.length + 3), by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
      have hsub : i + j - w.length = (i - (w.length + 3) + j) + 3 := by omega
      rw [hsub] at h'
      simpa using h'
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      refine ⟨i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      by_cases hij : i + j < w.length
      · rw [List.append_assoc, List.getElem?_append_left hij]
        rw [List.getElem?_append_left hij] at h'
        exact h'
      · rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)] at h'
        rcases show i + j - w.length = 0 ∨ i + j - w.length = 1 ∨ i + j - w.length = 2
            by omega with h0 | h0 | h0 <;> simp [h0] at h' ⊢
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      refine ⟨w.length + 3 + i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      have hsub : w.length + 3 + i + j - w.length = (i + j) + 3 := by omega
      rw [hsub]
      simpa using h'

end Papers.arxiv_2604_16759

