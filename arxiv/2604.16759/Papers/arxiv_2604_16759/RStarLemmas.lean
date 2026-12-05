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

public import «Papers».arxiv_2604_16759.FenHelpers

import Mathlib.Tactic.FinCases

/-!
# Reduction and Interior Reply Lemmas for Exceptional Boundary States $R_s^*$

This module formalizes the analysis of exceptional boundary states $R_s^*$ from Section 4
(`mainthm.tex`, Subsection 4.5, lines 271–357) of *A Weak Solution of Inverse Treblecross*
(`arXiv:2604.16759v2`):

1. **Adjacent vs. interior moves (`mainthm.tex:274-275`)**: `IsAdjacentMove w w'` holds when
   a legal move `w ↦ w'` places `X` next to an existing `X` on `w`; a move `Step w w'` with
   `¬ IsAdjacentMove w w'` is interior (distance at least two).
2. **Adjacent-move reduction (`lem:Rs_reduce`, `mainthm.tex:277-280`)**: any adjacent move from
   $w \in R_s^*$ reduces directly to a strictly smaller regular position of parity $-s$
   (`lem_Rs_reduce`, unifying `lem_Rs_reduce_dist1_single`, `lem_Rs_reduce_dist1_single_right`,
   `lem_Rs_reduce_dist1_between`, and `lem_Rs_reduce_dist1_between_right`).
3. **Interior-move replies (`lem:Rs_normal`, `mainthm.tex:296-299`)**: every interior move
   (distance at least two) from $w \in R_s^*$ admits a reply decomposing into a disjunctive sum
   of strictly smaller regular positions of total parity $s$ (`lem_Rs_normal`, unifying the
   distance-$2$ cases `lem_Rs_reduce_dist2_*` and the distance-$\ge 3$ cases `lem_Rs_normal_*`).
4. **Unified reactive and proactive interface**: `lem_Rs_proactive` and `lem_Rs_reactive`.

## Main declarations

- `Papers.«arxiv-2604.16759».IsAdjacentMove`, `Papers.«arxiv-2604.16759».isAdjacentMove_iff`,
  `Papers.«arxiv-2604.16759».isAdjacentMove_iff_legalMove`,
  `Papers.«arxiv-2604.16759».step_of_isAdjacentMove`,
  `Papers.«arxiv-2604.16759».isAdjacentMove_reverse`,
  `Papers.«arxiv-2604.16759».isAdjacentMove_reverse_iff`: adjacent moves and reflection symmetry.
- `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist1_single`,
  `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist1_single_right`,
  `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist1_between`,
  `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist1_between_right`: explicit adjacent reductions.
- `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist2_single`,
  `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist2_single_right`,
  `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist2_between`,
  `Papers.«arxiv-2604.16759».lem_Rs_reduce_dist2_between_right`: distance-$2$ interior replies.
- `Papers.«arxiv-2604.16759».lem_Rs_normal_single`,
  `Papers.«arxiv-2604.16759».lem_Rs_normal_single_right`,
  `Papers.«arxiv-2604.16759».lem_Rs_normal_between`: distance-$\ge 3$ interior replies.
- `Papers.«arxiv-2604.16759».lem_Rs_reduce`, `Papers.«arxiv-2604.16759».lem_Rs_normal`:
  exact `v2` formulations of `lem:Rs_reduce` and `lem:Rs_normal` on `InRStar`.
- `Papers.«arxiv-2604.16759».lem_Rs_proactive`,
  `Papers.«arxiv-2604.16759».lem_Rs_reactive`: unified strategies on `InRStar`.

## Source correspondence

- `mainthm.tex` (Section 4, Subsection 4.5, lines 271–357): `lem:Rs_reduce` (`lem_Rs_reduce`) and
  `lem:Rs_normal` (`lem_Rs_normal`, Tables `tab:exceptional6` and `tab:exceptional4X`).
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Adjacent Moves and Reflection Invariance (`mainthm.tex`, Subsection 4.5) -/

/-- A move `w ↦ w'` is adjacent if it places `X` next to an existing `X` on `w`
(`mainthm.tex`, Subsection 4.5, lines 274–275). -/
def IsAdjacentMove (w w' : Board) : Prop :=
  ∃ m : LegalMove w, w.set m.1 true = w' ∧
    ((∃ h : 0 < m.1.1,
      w[m.1.1 - 1]'(Nat.lt_trans (Nat.sub_lt h Nat.one_pos) m.1.2) = true) ∨
     (∃ h : m.1.1 + 1 < w.length, w[m.1.1 + 1]'h = true))

/-- `LegalMove` characterization of `IsAdjacentMove`. -/
theorem isAdjacentMove_iff_legalMove (w w' : Board) :
    IsAdjacentMove w w' ↔
      ∃ m : LegalMove w, w.set m.1 true = w' ∧
        ((∃ h : 0 < m.1.1,
          w[m.1.1 - 1]'(Nat.lt_trans (Nat.sub_lt h Nat.one_pos) m.1.2) = true) ∨
         (∃ h : m.1.1 + 1 < w.length, w[m.1.1 + 1]'h = true)) :=
  Iff.rfl

/-- Characterization of `IsAdjacentMove` via cell index `i : ℕ`. -/
@[simp]
theorem isAdjacentMove_iff (w w' : Board) :
    IsAdjacentMove w w' ↔
      ∃ i : ℕ, ∃ hi : i < w.length,
        w[i] = false ∧ ¬ HasThreeInARow (w.set i true) ∧ w.set i true = w' ∧
        ((∃ h : 0 < i, w[i - 1]'(Nat.lt_trans (Nat.sub_lt h Nat.one_pos) hi) = true) ∨
         (∃ h : i + 1 < w.length, w[i + 1]'h = true)) := by
  constructor
  · rintro ⟨⟨⟨i, hi⟩, hf, h3⟩, hm, hadj⟩
    exact ⟨i, hi, hf, h3, hm, hadj⟩
  · rintro ⟨i, hi, hf, h3, hm, hadj⟩
    exact ⟨⟨⟨i, hi⟩, hf, h3⟩, hm, hadj⟩

/-- Every adjacent move is a valid single move `Step w w'`. -/
theorem step_of_isAdjacentMove {w w' : Board} (h : IsAdjacentMove w w') : Step w w' := by
  rcases h with ⟨m, hm, _⟩
  exact (step_iff w w').mpr ⟨m, hm⟩

private theorem reverse_set_eq (w : Board) {i : ℕ} (hi : i < w.length) (b : Bool) :
    w.reverse.set (w.length - 1 - i) b = (w.set i b).reverse := by
  apply List.ext_getElem
  · simp
  · intro k hk1 _
    have hlen : k < w.length := by simpa using hk1
    simp only [List.getElem_reverse, List.getElem_set, List.length_set]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl

/-- Adjacent moves commute with spatial reflection `List.reverse`. -/
theorem isAdjacentMove_reverse {w w' : Board} (h : IsAdjacentMove w w') :
    IsAdjacentMove w.reverse w'.reverse := by
  rw [isAdjacentMove_iff_legalMove] at h ⊢
  rcases h with ⟨m, rfl, hadj⟩
  have hset := reverse_set_eq w m.1.2 true
  refine ⟨mkLegalMove (w.length - 1 - m.1.1) (by simp; omega)
    (by
      rw [List.getElem_reverse]
      have hid : w.length - 1 - (w.length - 1 - m.1.1) = m.1.1 := by omega
      have h0 : w[m.1.1] = false := m.2.1
      simpa [List.length_reverse, hid] using h0)
    (by
      rw [hset, hasThreeInARow_reverse]
      exact m.2.2), hset, ?_⟩
  simp only [mkLegalMove_val]
  rcases hadj with ⟨hm0, hw_left⟩ | ⟨hm1, hw_right⟩
  · refine Or.inr ⟨by simp; omega, ?_⟩
    rw [List.getElem_reverse]
    have hid : w.length - 1 - (w.length - 1 - m.1.1 + 1) = m.1.1 - 1 := by omega
    simpa [List.length_reverse, hid] using hw_left
  · refine Or.inl ⟨by omega, ?_⟩
    rw [List.getElem_reverse]
    have hid : w.length - 1 - (w.length - 1 - m.1.1 - 1) = m.1.1 + 1 := by omega
    simpa [List.length_reverse, hid] using hw_right

/-- Spatial reflection preserves adjacency of moves. -/
theorem isAdjacentMove_reverse_iff (w w' : Board) :
    IsAdjacentMove w.reverse w'.reverse ↔ IsAdjacentMove w w' := by
  constructor
  · intro h
    simpa using isAdjacentMove_reverse h
  · exact isAdjacentMove_reverse

private theorem emptyBoard_getElem?_lt {a i : ℕ} (hi : i < a) :
    (emptyBoard a)[i]? = some false := by
  rw [emptyBoard, List.getElem?_replicate, ite_eq_left_iff]
  intro h
  exact absurd hi h

private theorem singleX_zero_move_idx {a b₁ b₂ : ℕ} (hb : b₁ + b₂ + 1 = a)
    {m : LegalMove (singleX 0 a)} (hm : (singleX 0 a).set m.1 true = betweenX 0 b₁ b₂) :
    m.1.1 = 1 + b₁ := by
  by_contra hne
  have hget := congrArg (fun l : Board ↦ l[1 + b₁]?) hm
  rw [List.getElem?_set_ne (by simpa using hne)] at hget
  have hL : (betweenX 0 b₁ b₂)[1 + b₁]? = some true := by
    have hsplit : betweenX 0 b₁ b₂ = ([true] ++ emptyBoard b₁) ++ ([true] ++ emptyBoard b₂) := by
      simp [betweenX, List.append_assoc]
    rw [hsplit, List.getElem?_append_right (by simp),
      show 1 + b₁ - ([true] ++ emptyBoard b₁).length = 0 by simp; omega]
    rfl
  have hR : (singleX 0 a)[1 + b₁]? = some false := by
    rw [singleX_zero_left, List.getElem?_append_right (by simp),
      show 1 + b₁ - ([true] : Board).length = b₁ by simp,
      emptyBoard_getElem?_lt (by omega)]
  rw [hL, hR] at hget
  cases hget

private theorem isAdjacentMove_singleX_zero_iff {a b₁ b₂ : ℕ} (hb : b₁ + b₂ + 1 = a)
    (hstep : Step (singleX 0 a) (betweenX 0 b₁ b₂)) :
    IsAdjacentMove (singleX 0 a) (betweenX 0 b₁ b₂) ↔ b₁ = 0 := by
  constructor
  · rintro ⟨m, hm, hadj⟩
    have hm_idx := singleX_zero_move_idx hb hm
    rcases hadj with ⟨_, hL⟩ | ⟨hlt, hR⟩
    · by_contra hb1
      have hL' : (singleX 0 a)[b₁]? = some true := by
        have hid : m.1.1 - 1 = b₁ := by omega
        rw [← hid, List.getElem?_eq_getElem (by simp; omega), hL]
      have hfalse : (singleX 0 a)[b₁]? = some false := by
        rw [singleX_zero_left, List.getElem?_append_right (by simp; omega),
          show b₁ - ([true] : Board).length = b₁ - 1 by simp,
          emptyBoard_getElem?_lt (by omega)]
      rw [hfalse] at hL'
      cases hL'
    · have hlt' : m.1.1 + 1 < 1 + a := by simpa using hlt
      have hR' : (singleX 0 a)[b₁ + 2]? = some true := by
        have hid : m.1.1 + 1 = b₁ + 2 := by omega
        rw [← hid, List.getElem?_eq_getElem hlt, hR]
      have hfalse : (singleX 0 a)[b₁ + 2]? = some false := by
        rw [singleX_zero_left, List.getElem?_append_right (by simp),
          show b₁ + 2 - ([true] : Board).length = b₁ + 1 by simp,
          emptyBoard_getElem?_lt (by omega)]
      rw [hfalse] at hR'
      cases hR'
  · intro hb0
    obtain ⟨m, hm⟩ := (step_iff _ _).mp hstep
    have hm_idx := singleX_zero_move_idx hb hm
    subst hb0
    refine (isAdjacentMove_iff_legalMove _ _).mpr ⟨m, hm, Or.inl ⟨by omega, ?_⟩⟩
    have hsub : m.1.1 - 1 = 0 := by omega
    simp [hsub, singleX]

private theorem betweenX_ends_zero_move_idx {a m₁ m₂ : ℕ} (hm : m₁ + m₂ + 1 = a)
    {m : LegalMove (betweenX 0 a 0)}
    (hset : (betweenX 0 a 0).set m.1 true =
      [true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true]) :
    m.1.1 = 1 + m₁ := by
  by_contra hne
  have hget := congrArg (fun l : Board ↦ l[1 + m₁]?) hset
  rw [List.getElem?_set_ne (by simpa using hne)] at hget
  have hL : ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true])[1 + m₁]? =
      some true := by
    have hsplit : [true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true] =
        ([true] ++ emptyBoard m₁) ++ ([true] ++ emptyBoard m₂ ++ [true]) := by
      simp [List.append_assoc]
    rw [hsplit, List.getElem?_append_right (by simp),
      show 1 + m₁ - ([true] ++ emptyBoard m₁).length = 0 by simp; omega]
    rfl
  have hR : (betweenX 0 a 0)[1 + m₁]? = some false := by
    rw [betweenX_ends_zero, List.append_assoc, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp; omega),
      show 1 + m₁ - ([true] : Board).length = m₁ by simp,
      emptyBoard_getElem?_lt (by omega)]
  rw [hL, hR] at hget
  cases hget

private theorem isAdjacentMove_betweenX_ends_iff {a m₁ m₂ : ℕ} (hm : m₁ + m₂ + 1 = a)
    (hstep : Step (betweenX 0 a 0)
      ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true])) :
    IsAdjacentMove (betweenX 0 a 0)
      ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true]) ↔
      m₁ = 0 ∨ m₂ = 0 := by
  constructor
  · rintro ⟨m, hset, hadj⟩
    have hm_idx := betweenX_ends_zero_move_idx hm hset
    by_contra hnone
    have hm1 : 1 ≤ m₁ := by omega
    have hm2 : 1 ≤ m₂ := by omega
    rcases hadj with ⟨_, hL⟩ | ⟨hlt, hR⟩
    · have hL' : (betweenX 0 a 0)[m₁]? = some true := by
        have hid : m.1.1 - 1 = m₁ := by omega
        rw [← hid, List.getElem?_eq_getElem (by simp; omega), hL]
      have hfalse : (betweenX 0 a 0)[m₁]? = some false := by
        rw [betweenX_ends_zero, List.append_assoc, List.getElem?_append_right (by simp; omega),
          List.getElem?_append_left (by simp; omega),
          show m₁ - ([true] : Board).length = m₁ - 1 by simp,
          emptyBoard_getElem?_lt (by omega)]
      rw [hfalse] at hL'
      cases hL'
    · have hlt' : m.1.1 + 1 < 1 + a + 1 := by simpa using hlt
      have hR' : (betweenX 0 a 0)[m₁ + 2]? = some true := by
        have hid : m.1.1 + 1 = m₁ + 2 := by omega
        rw [← hid, List.getElem?_eq_getElem hlt, hR]
      have hfalse : (betweenX 0 a 0)[m₁ + 2]? = some false := by
        rw [betweenX_ends_zero, List.append_assoc, List.getElem?_append_right (by simp),
          List.getElem?_append_left (by simp; omega),
          show m₁ + 2 - ([true] : Board).length = m₁ + 1 by simp,
          emptyBoard_getElem?_lt (by omega)]
      rw [hfalse] at hR'
      cases hR'
  · intro h0
    obtain ⟨m, hset⟩ := (step_iff _ _).mp hstep
    have hm_idx := betweenX_ends_zero_move_idx hm hset
    rcases h0 with rfl | rfl
    · refine (isAdjacentMove_iff_legalMove _ _).mpr ⟨m, hset, Or.inl ⟨by omega, ?_⟩⟩
      have hsub : m.1.1 - 1 = 0 := by omega
      simp [hsub, betweenX]
    · refine (isAdjacentMove_iff_legalMove _ _).mpr ⟨m, hset, Or.inr ⟨by simp; omega, ?_⟩⟩
      have hadd : m.1.1 + 1 = a + 1 := by omega
      simp only [hadd, betweenX_ends_zero]
      rw [List.getElem_append_right (by simp)]
      simp

/-! ### 2. Distance-1 and Distance-2 Case Lemmas (`lem:Rs_reduce`, `lem:Rs_normal`) -/

/-- Distance-$1$ proximity move on a single-end state in $R_s^*$ reduces directly to a regular
position of parity $-s$ with strictly fewer empty cells. -/
theorem lem_Rs_reduce_dist1_single {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 6) ∨ (s = -1 ∧ a % 10 = 1)) :
    ∃ r : Board, (InR0 (-s) r ∨ InR1 (-s) r) ∧ emptyCount r < a ∧
      (treblecrossGame ([true, true] ++ emptyBoard (a - 1))).Equiv (treblecrossGame r) := by
  by_cases ha1 : a = 1
  · subst ha1
    rcases hs with ⟨_, hmod⟩ | ⟨rfl, _⟩
    · omega
    · refine ⟨emptyBoard 0, Or.inl ((inR0_iff (-(-1)) (emptyBoard 0)).mpr ⟨0, rfl, by decide⟩),
        by simp, ?_⟩
      simpa using equiv_XX_zero.trans equiv_emptyBoard_zero.symm
  · have ha2 : 2 ≤ a := by omega
    refine ⟨emptyBoard (a - 2), Or.inl ((inR0_iff (-s) _).mpr ⟨a - 2, rfl, ?_⟩),
      by simp; omega, ?_⟩
    · rw [chi1_natCast_mod]
      rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
      · have hmod2 : (a - 2) % 10 = 4 := by omega
        rw [hmod2]
        decide
      · have hmod2 : (a - 2) % 10 = 9 := by omega
        rw [hmod2]
        decide
    · have heq := equiv_XX_emptyBoard (n := a - 1) (by omega)
      rwa [show a - 1 - 1 = a - 2 by omega] at heq

/-- Symmetric right-end distance-$1$ proximity move on a single-end state in $R_s^*$. -/
theorem lem_Rs_reduce_dist1_single_right {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 6) ∨ (s = -1 ∧ a % 10 = 1)) :
    ∃ r : Board, (InR0 (-s) r ∨ InR1 (-s) r) ∧ emptyCount r < a ∧
      (treblecrossGame (emptyBoard (a - 1) ++ [true, true])).Equiv (treblecrossGame r) := by
  obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_single hs
  have hrev := equiv_reverse (emptyBoard (a - 1) ++ [true, true])
  have hlist : (emptyBoard (a - 1) ++ [true, true]).reverse = [true, true] ++ emptyBoard (a - 1) :=
    by simp
  rw [hlist] at hrev
  exact ⟨r, hr, hlt, hrev.symm.trans heq⟩

/-- Distance-$1$ proximity move on a double-end state in $R_s^*$ reduces directly to $R_{-s}^{(1)}$
with strictly fewer empty cells. -/
theorem lem_Rs_reduce_dist1_between {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 4) ∨ (s = -1 ∧ a % 10 = 9)) :
    ∃ r : Board, InR1 (-s) r ∧ emptyCount r < a ∧
      (treblecrossGame ([true, true] ++ emptyBoard (a - 1) ++ [true])).Equiv
        (treblecrossGame r) := by
  have ha4 : 4 ≤ a := by omega
  refine ⟨singleX (a - 2) 0, (inR1_iff (-s) _).mpr ⟨a - 2, 0, rfl, ?_⟩, by simp; omega, ?_⟩
  · rw [chi2_natCast_mod]
    rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
    · have hmod2 : (a - 2) % 10 = 2 := by omega
      rw [hmod2]
      decide
    · have hmod2 : (a - 2) % 10 = 7 := by omega
      rw [hmod2]
      decide
  · have heq := equiv_XX_emptyBoard_X (m := a - 1) (b := 0) (by omega)
    simpa [List.append_assoc, show a - 1 - 1 = a - 2 by omega] using heq

/-- Symmetric right-end distance-$1$ proximity move on a double-end state in $R_s^*$. -/
theorem lem_Rs_reduce_dist1_between_right {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 4) ∨ (s = -1 ∧ a % 10 = 9)) :
    ∃ r : Board, InR1 (-s) r ∧ emptyCount r < a ∧
      (treblecrossGame ([true] ++ emptyBoard (a - 1) ++ [true, true])).Equiv
        (treblecrossGame r) := by
  obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_between hs
  have hrev := equiv_reverse ([true] ++ emptyBoard (a - 1) ++ [true, true])
  have hlist : ([true] ++ emptyBoard (a - 1) ++ [true, true]).reverse =
      [true, true] ++ emptyBoard (a - 1) ++ [true] := by simp
  rw [hlist] at hrev
  exact ⟨r, hr, hlt, hrev.symm.trans heq⟩

private theorem isValidBoard_X_a_XX_b {a b : ℕ} (ha : 1 ≤ a) :
    IsValidBoard ([true] ++ emptyBoard a ++ [true, true] ++ emptyBoard b) := by
  rw [isValidBoard_iff]
  by_cases hb : b = 0
  · subst hb
    rw [emptyBoard_zero, List.append_nil, ← hasThreeInARow_reverse]
    have hrev : ([true] ++ emptyBoard a ++ [true, true]).reverse =
        [true, true, false] ++ singleX (a - 1) 0 := by
      rw [emptyBoard_pred_succ ha]
      simp [singleX]
    rw [hrev, hasThreeInARow_XX1_append]
    exact isValidBoard_singleX (a - 1) 0
  · have hb1 : 1 ≤ b := by omega
    have hlist : [true] ++ emptyBoard a ++ [true, true] ++ emptyBoard b =
        singleX 0 (a - 1) ++ [false, true, true, false] ++ emptyBoard (b - 1) := by
      rw [emptyBoard_pred_succ ha, emptyBoard_pred_cons hb1]
      simp [singleX]
    rw [hlist, hasThreeInARow_append_1XX1_append]
    rintro (h | h)
    · exact isValidBoard_singleX 0 (a - 1) h
    · exact isValidBoard_emptyBoard (b - 1) h

private theorem isValidBoard_X_a_XX_b_X {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsValidBoard ([true] ++ emptyBoard a ++ [true, true] ++ emptyBoard b ++ [true]) := by
  rw [isValidBoard_iff]
  have hlist : [true] ++ emptyBoard a ++ [true, true] ++ emptyBoard b ++ [true] =
      singleX 0 (a - 1) ++ [false, true, true, false] ++ singleX (b - 1) 0 := by
    rw [emptyBoard_pred_succ ha, emptyBoard_pred_cons hb]
    simp [singleX]
  rw [hlist, hasThreeInARow_append_1XX1_append]
  rintro (h | h)
  · exact isValidBoard_singleX 0 (a - 1) h
  · exact isValidBoard_singleX (b - 1) 0 h

/-- Distance-$2$ interior move reply on a single-end state in $R_s^*$ (`lem:Rs_normal`, Table 1,
$a \equiv 1 \pmod{10}$): playing adjacent right of the new piece reduces to $R_s^{(0)}$ with
fewer empty cells. -/
theorem lem_Rs_reduce_dist2_single {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 6) ∨ (s = -1 ∧ a % 10 = 1)) (ha : 2 ≤ a) :
    ∃ v : Board, Step ([true, false, true] ++ emptyBoard (a - 2)) v ∧
      ∃ r : Board, InR0 s r ∧ emptyCount r < a ∧
        (treblecrossGame v).Equiv (treblecrossGame r) := by
  have ha6 : 6 ≤ a := by omega
  refine ⟨[true, false, true, true] ++ emptyBoard (a - 3), ?_,
    emptyBoard (a - 4), (inR0_iff s _).mpr ⟨a - 4, rfl, ?_⟩, by simp; omega, ?_⟩
  · have hv : IsValidBoard (emptyBoard 0 ++ [true] ++ emptyBoard 1 ++ [true] ++
        emptyBoard 0 ++ [true] ++ emptyBoard (a - 3)) := by
      have hlist : emptyBoard 0 ++ [true] ++ emptyBoard 1 ++ [true] ++
          emptyBoard 0 ++ [true] ++ emptyBoard (a - 3) =
          [true, false, true, true] ++ emptyBoard (a - 3) := by simp [emptyBoard]
      rw [hlist, isValidBoard_iff, hasThreeInARow_X1XX_append,
        emptyBoard_pred_cons (n := a - 3) (by omega), show a - 3 - 1 = a - 4 by omega]
      have hcons : [false, true, true] ++ (false :: emptyBoard (a - 4)) =
          false :: ([true, true, false] ++ emptyBoard (a - 4)) := rfl
      rw [hcons, hasThreeInARow_false_cons, hasThreeInARow_XX1_append]
      exact isValidBoard_emptyBoard (a - 4)
    have hstep := step_betweenX_right (a := 0) (m := 1) (b := a - 2) (b₁ := 0) (b₂ := a - 3)
      (by omega) hv
    simpa [betweenX, emptyBoard_one, List.append_assoc] using hstep
  · rw [chi1_natCast_mod]
    rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
    · have hmod4 : (a - 4) % 10 = 2 := by omega
      rw [hmod4]
      decide
    · have hmod4 : (a - 4) % 10 = 7 := by omega
      rw [hmod4]
      decide
  · have hvlist : [true, false, true, true] ++ emptyBoard (a - 3) =
        [true, false, true] ++ ([true] ++ emptyBoard (a - 3)) := rfl
    have heq1 := (relabelling_X1X_append ([true] ++ emptyBoard (a - 3))).equiv
    have heq2 := equiv_XX_emptyBoard (n := a - 3) (by omega)
    rw [show a - 3 - 1 = a - 4 by omega] at heq2
    exact (hvlist ▸ heq1).trans (by simpa [List.append_assoc] using heq2)

/-- Symmetric right-end distance-$2$ interior reply on a single-end state in $R_s^*$. -/
theorem lem_Rs_reduce_dist2_single_right {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 6) ∨ (s = -1 ∧ a % 10 = 1)) (ha : 2 ≤ a) :
    ∃ v : Board, Step (emptyBoard (a - 2) ++ [true, false, true]) v ∧
      ∃ r : Board, InR0 s r ∧ emptyCount r < a ∧
        (treblecrossGame v).Equiv (treblecrossGame r) := by
  obtain ⟨v, hstep, r, hr, hlt, heq⟩ := lem_Rs_reduce_dist2_single hs ha
  have hrev := step_reverse hstep
  have hlist : ([true, false, true] ++ emptyBoard (a - 2)).reverse =
      emptyBoard (a - 2) ++ [true, false, true] := by simp
  rw [hlist] at hrev
  exact ⟨v.reverse, hrev, r, hr, hlt, (equiv_reverse v).trans heq⟩

/-- Distance-$2$ interior move reply on a double-end state in $R_s^*$ (`lem:Rs_normal`, Table 2,
$a \equiv 1 \pmod{10}$): playing adjacent right of the middle piece reduces to $R_s^{(1)}$ with
fewer empty cells. -/
theorem lem_Rs_reduce_dist2_between {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 4) ∨ (s = -1 ∧ a % 10 = 9)) :
    ∃ v : Board, Step ([true, false, true] ++ emptyBoard (a - 2) ++ [true]) v ∧
      ∃ r : Board, InR1 s r ∧ emptyCount r < a ∧
        (treblecrossGame v).Equiv (treblecrossGame r) := by
  have ha4 : 4 ≤ a := by omega
  have hw_eq : [true, false, true] ++ emptyBoard (a - 2) ++ [true] =
      [true, false, true] ++ (false :: (emptyBoard (a - 3) ++ [true])) := by
    simp only [emptyBoard_pred_cons (n := a - 2) (by omega),
      show a - 2 - 1 = a - 3 by omega, List.append_assoc, List.cons_append]
  have hset : ([true, false, true] ++ emptyBoard (a - 2) ++ [true]).set 3 true =
      [true, false, true, true] ++ emptyBoard (a - 3) ++ [true] := by
    rw [hw_eq]
    simp
  have hv_valid : IsValidBoard ([true, false, true, true] ++ emptyBoard (a - 3) ++ [true]) := by
    rw [isValidBoard_iff]
    have hlist : [true, false, true, true] ++ emptyBoard (a - 3) ++ [true] =
        [true, false, true, true] ++ (emptyBoard (a - 3) ++ [true]) := by
      simp
    rw [hlist, hasThreeInARow_X1XX_append, emptyBoard_pred_cons (n := a - 3) (by omega),
      show a - 3 - 1 = a - 4 by omega]
    have hcons : [false, true, true] ++ (false :: emptyBoard (a - 4) ++ [true]) =
        false :: ([true, true, false] ++ (emptyBoard (a - 4) ++ [true])) := by simp
    rw [hcons, hasThreeInARow_false_cons, hasThreeInARow_XX1_append]
    simpa [singleX, isValidBoard_iff] using isValidBoard_singleX (a - 4) 0
  have hw_len : 3 < ([true, false, true] ++ emptyBoard (a - 2) ++ [true]).length := by simp
  have hw_get : ([true, false, true] ++ emptyBoard (a - 2) ++ [true])[3]'hw_len = false := by
    simp only [hw_eq]
    rfl
  have hstep : Step ([true, false, true] ++ emptyBoard (a - 2) ++ [true])
      ([true, false, true, true] ++ emptyBoard (a - 3) ++ [true]) := by
    rw [step_iff]
    refine ⟨mkLegalMove 3 hw_len hw_get ?_, hset⟩
    rw [hset]
    exact hv_valid
  refine ⟨[true, false, true, true] ++ emptyBoard (a - 3) ++ [true], hstep,
    singleX (a - 4) 0, (inR1_iff s _).mpr ⟨a - 4, 0, rfl, ?_⟩, by simp; omega, ?_⟩
  · rw [chi2_natCast_mod]
    rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
    · have hmod4 : (a - 4) % 10 = 0 := by omega
      rw [hmod4]
      decide
    · have hmod4 : (a - 4) % 10 = 5 := by omega
      rw [hmod4]
      decide
  · have hvlist : [true, false, true, true] ++ emptyBoard (a - 3) ++ [true] =
        [true, false, true] ++ ([true] ++ emptyBoard (a - 3) ++ [true]) := by
      simp
    have heq1 := (relabelling_X1X_append ([true] ++ emptyBoard (a - 3) ++ [true])).equiv
    have heq2 := equiv_XX_emptyBoard_X (m := a - 3) (b := 0) (by omega)
    rw [show a - 3 - 1 = a - 4 by omega] at heq2
    exact (hvlist ▸ heq1).trans (by simpa [List.append_assoc] using heq2)

/-- Symmetric right-end distance-$2$ interior reply on a double-end state in $R_s^*$. -/
theorem lem_Rs_reduce_dist2_between_right {s : ℤ} {a : ℕ}
    (hs : (s = 1 ∧ a % 10 = 4) ∨ (s = -1 ∧ a % 10 = 9)) :
    ∃ v : Board, Step ([true] ++ emptyBoard (a - 2) ++ [true, false, true]) v ∧
      ∃ r : Board, InR1 s r ∧ emptyCount r < a ∧
        (treblecrossGame v).Equiv (treblecrossGame r) := by
  obtain ⟨v, hstep, r, hr, hlt, heq⟩ := lem_Rs_reduce_dist2_between hs
  have hrev := step_reverse hstep
  have hlist : ([true, false, true] ++ emptyBoard (a - 2) ++ [true]).reverse =
      [true] ++ emptyBoard (a - 2) ++ [true, false, true] := by simp
  rw [hlist] at hrev
  exact ⟨v.reverse, hrev, r, hr, hlt, (equiv_reverse v).trans heq⟩

/-! ### 3. Distance-≥3 Interior Replies (`lem:Rs_normal`) -/

private theorem zmod_single_normal_choice (x y : ZMod 10) (s : ℤ)
    (hs : (s = 1 ∧ x + y + 1 = 6) ∨ (s = -1 ∧ x + y + 1 = 1)) :
    (chi2 (x - 1) ≠ 0 ∧ chi2 (x - 1) * chi1 (y - 2) = s) ∨
    (chi2 (x - 2) ≠ 0 ∧ chi2 (x - 2) * chi1 (y - 1) = s) ∨
    (x - 2 = 1 ∧ (-1) * chi1 (y - 1) = s) ∨
    (x - 2 = 6 ∧ 1 * chi1 (y - 1) = s) := by
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> fin_cases x <;> fin_cases y <;> revert h <;> decide

private theorem zmod_between_normal_choice (x y : ZMod 10) (s : ℤ)
    (hs : (s = 1 ∧ x + y + 1 = 4) ∨ (s = -1 ∧ x + y + 1 = 9)) :
    (chi2 (x - 1) ≠ 0 ∧ chi2 (y - 2) ≠ 0 ∧ chi2 (x - 1) * chi2 (y - 2) = s) ∨
    (chi2 (x - 2) ≠ 0 ∧ chi2 (y - 1) ≠ 0 ∧ chi2 (x - 2) * chi2 (y - 1) = s) := by
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> fin_cases x <;> fin_cases y <;> revert h <;> decide

private theorem mod_ten_of_zmod_eq {n k : ℕ} (hk : k < 10)
    (h : (n : ZMod 10) = (k : ZMod 10)) : n % 10 = k := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hk] using hv

private theorem step_betweenX_zero_left_adj_right {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Step (betweenX 0 a b) ([true] ++ emptyBoard a ++ [true, true] ++ emptyBoard (b - 1)) := by
  have hv : IsValidBoard (emptyBoard 0 ++ [true] ++ emptyBoard a ++ [true] ++
      emptyBoard 0 ++ [true] ++ emptyBoard (b - 1)) := by
    simpa [List.append_assoc] using isValidBoard_X_a_XX_b (a := a) (b := b - 1) ha
  have hstep := step_betweenX_right (a := 0) (m := a) (b := b) (b₁ := 0) (b₂ := b - 1)
    (by omega) hv
  simpa [List.append_assoc] using hstep

private theorem step_betweenX_zero_left_adj_left {a b : ℕ} (ha : 2 ≤ a) :
    Step (betweenX 0 a b) ([true] ++ emptyBoard (a - 1) ++ [true, true] ++ emptyBoard b) := by
  have hv : IsValidBoard (emptyBoard 0 ++ [true] ++ emptyBoard (a - 1) ++ [true] ++
      emptyBoard 0 ++ [true] ++ emptyBoard b) := by
    simpa [List.append_assoc] using isValidBoard_X_a_XX_b (a := a - 1) (b := b) (by omega)
  have hstep := step_betweenX_middle (a := 0) (m := a) (b := b) (m₁ := a - 1) (m₂ := 0)
    (by omega) hv
  simpa [List.append_assoc] using hstep

private theorem step_X_a_X_b_X_adj_right {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    Step ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b ++ [true])
      ([true] ++ emptyBoard a ++ [true, true] ++ emptyBoard (b - 1) ++ [true]) := by
  have hw : [true] ++ emptyBoard a ++ [true] ++ emptyBoard b ++ [true] =
      ([true] ++ emptyBoard a ++ [true]) ++ (false :: (emptyBoard (b - 1) ++ [true])) := by
    simp only [emptyBoard_pred_cons (n := b) (by omega), List.append_assoc, List.cons_append]
  have hset : ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b ++ [true]).set (a + 2) true =
      [true] ++ emptyBoard a ++ [true, true] ++ emptyBoard (b - 1) ++ [true] := by
    rw [hw, List.set_append_right (a + 2) true (by simp)]
    have hsub : a + 2 - ([true] ++ emptyBoard a ++ [true]).length = 0 := by simp
    rw [hsub]
    simp
  have hw_len : a + 2 <
      ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b ++ [true]).length := by
    simp
  have hw_get :
      ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b ++ [true])[a + 2]'hw_len = false := by
    simp only [hw]
    rw [List.getElem_append_right (by simp)]
    simp
  rw [step_iff]
  refine ⟨mkLegalMove (a + 2) hw_len hw_get ?_, hset⟩
  rw [hset]
  exact isValidBoard_X_a_XX_b_X ha (by omega)

private theorem step_X_a_X_b_X_adj_left {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    Step ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b ++ [true])
      ([true] ++ emptyBoard (a - 1) ++ [true, true] ++ emptyBoard b ++ [true]) := by
  have hrev := step_reverse (step_X_a_X_b_X_adj_right (a := b) (b := a) hb ha)
  simpa [List.append_assoc] using hrev

/-- Distance-$\ge 3$ interior move reply for single-end states in $R_s^*$ (`lem:Rs_normal`,
Table 1). -/
theorem lem_Rs_normal_single {s : ℤ} {m a b : ℕ}
    (hs : (s = 1 ∧ m % 10 = 6) ∨ (s = -1 ∧ m % 10 = 1))
    (hsum : a + b + 1 = m) (ha : 2 ≤ a) :
    ∃ v : Board, Step (betweenX 0 a b) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < m ∧ emptyCount v₂ < m ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  have hs_pm : s = 1 ∨ s = -1 := hs.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨[true] ++ emptyBoard (a - 1) ++ [true, true],
      by simpa using step_betweenX_zero_left_adj_left (b := 0) ha,
      singleX 0 (a - 2), emptyBoard 0, s, 1, hs_pm, Or.inl rfl,
      (inRegular_iff s _).mpr (Or.inr (Or.inl ((inR1_iff s _).mpr ⟨0, a - 2, rfl, ?_⟩))),
      (inRegular_iff 1 _).mpr (Or.inl ((inR0_iff 1 _).mpr ⟨0, rfl, by decide⟩)),
      mul_one s, by simp; omega, by simp; omega, ?_⟩
    · rw [Nat.cast_zero, show chi2 (0 : ZMod 10) = 1 by decide, one_mul, chi2_natCast_mod]
      rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
      · have hmod2 : (a - 2) % 10 = 3 := by omega
        rw [hmod2]; decide
      · have hm11 : 11 ≤ m := by omega
        have hmod2 : (a - 2) % 10 = 8 := by omega
        rw [hmod2]; decide
    · have heq := equiv_X_emptyBoard_XX (a := 0) (m := a - 1) (by omega)
      rw [show a - 1 - 1 = a - 2 by omega] at heq
      have heq' : (treblecrossGame ([true] ++ emptyBoard (a - 1) ++ [true, true])).Equiv
          (treblecrossGame (singleX 0 (a - 2))) := by simpa using heq
      exact heq'.trans (equiv_add_emptyBoard_zero (singleX 0 (a - 2)))
  · by_cases hb1 : b = 1
    · subst hb1
      refine ⟨[true] ++ emptyBoard a ++ [true, true],
        by simpa using step_betweenX_zero_left_adj_right (a := a) (b := 1) (by omega) le_rfl,
        singleX 0 (a - 1), emptyBoard 0, s, 1, hs_pm, Or.inl rfl,
        (inRegular_iff s _).mpr (Or.inr (Or.inl ((inR1_iff s _).mpr ⟨0, a - 1, rfl, ?_⟩))),
        (inRegular_iff 1 _).mpr (Or.inl ((inR0_iff 1 _).mpr ⟨0, rfl, by decide⟩)),
        mul_one s, by simp; omega, by simp; omega, ?_⟩
      · rw [Nat.cast_zero, show chi2 (0 : ZMod 10) = 1 by decide, one_mul, chi2_natCast_mod]
        rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
        · have hmod1 : (a - 1) % 10 = 3 := by omega
          rw [hmod1]; decide
        · have hm11 : 11 ≤ m := by omega
          have hmod1 : (a - 1) % 10 = 8 := by omega
          rw [hmod1]; decide
      · have heq := equiv_X_emptyBoard_XX (a := 0) (m := a) (by omega)
        have heq' : (treblecrossGame ([true] ++ emptyBoard a ++ [true, true])).Equiv
            (treblecrossGame (singleX 0 (a - 1))) := by simpa using heq
        exact heq'.trans (equiv_add_emptyBoard_zero (singleX 0 (a - 1)))
    · have hb2 : 2 ≤ b := by omega
      have hzmod : (s = 1 ∧ (a : ZMod 10) + (b : ZMod 10) + 1 = 6) ∨
          (s = -1 ∧ (a : ZMod 10) + (b : ZMod 10) + 1 = 1) := by
        have hcast : (a : ZMod 10) + (b : ZMod 10) + 1 = (m : ZMod 10) := by
          simpa using congrArg (Nat.cast (R := ZMod 10)) hsum
        rw [hcast, ← ZMod.natCast_mod m 10]
        rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
        · exact Or.inl ⟨rfl, by rw [hmod]; rfl⟩
        · exact Or.inr ⟨rfl, by rw [hmod]; rfl⟩
      rcases zmod_single_normal_choice (a : ZMod 10) (b : ZMod 10) s hzmod with
          ⟨hne, hmul⟩ | ⟨hne, hmul⟩ | ⟨hmod, hmul⟩ | ⟨hmod, hmul⟩
      · have ha1 : ((a - 1 : ℕ) : ZMod 10) = (a : ZMod 10) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
        have hb2' : ((b - 2 : ℕ) : ZMod 10) = (b : ZMod 10) - 2 := by
          exact_mod_cast Nat.cast_sub hb2
        rw [← ha1] at hne hmul
        rw [← hb2'] at hmul
        have hs1 : chi2 ((a - 1 : ℕ) : ZMod 10) = 1 ∨ chi2 ((a - 1 : ℕ) : ZMod 10) = -1 :=
          (chi2_eq_zero_or_one_or_neg_one _).resolve_left hne
        refine ⟨[true] ++ emptyBoard a ++ [true, true] ++ emptyBoard (b - 1),
          step_betweenX_zero_left_adj_right (by omega) (by omega),
          singleX 0 (a - 1), emptyBoard (b - 2),
          chi2 ((a - 1 : ℕ) : ZMod 10), chi1 ((b - 2 : ℕ) : ZMod 10),
          hs1, chi1_eq_one_or_neg_one _,
          (inRegular_iff _ _).mpr (Or.inr (Or.inl ((inR1_iff _ _).mpr
            ⟨0, a - 1, rfl, by simp [show chi2 (0 : ZMod 10) = 1 by decide]⟩))),
          (inRegular_iff _ _).mpr (Or.inl ((inR0_iff _ _).mpr ⟨b - 2, rfl, rfl⟩)),
          hmul, by simp; omega, by simp; omega, ?_⟩
        have heq := equiv_mid_XX_singleX (a := 0) (m := a) (b := b - 1) (by omega) (by omega)
        simpa [show b - 1 - 1 = b - 2 by omega] using heq
      · have ha2' : ((a - 2 : ℕ) : ZMod 10) = (a : ZMod 10) - 2 := by
          exact_mod_cast Nat.cast_sub ha
        have hb1' : ((b - 1 : ℕ) : ZMod 10) = (b : ZMod 10) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
        rw [← ha2'] at hne hmul
        rw [← hb1'] at hmul
        have hs1 : chi2 ((a - 2 : ℕ) : ZMod 10) = 1 ∨ chi2 ((a - 2 : ℕ) : ZMod 10) = -1 :=
          (chi2_eq_zero_or_one_or_neg_one _).resolve_left hne
        refine ⟨[true] ++ emptyBoard (a - 1) ++ [true, true] ++ emptyBoard b,
          step_betweenX_zero_left_adj_left ha,
          singleX 0 (a - 2), emptyBoard (b - 1),
          chi2 ((a - 2 : ℕ) : ZMod 10), chi1 ((b - 1 : ℕ) : ZMod 10),
          hs1, chi1_eq_one_or_neg_one _,
          (inRegular_iff _ _).mpr (Or.inr (Or.inl ((inR1_iff _ _).mpr
            ⟨0, a - 2, rfl, by simp [show chi2 (0 : ZMod 10) = 1 by decide]⟩))),
          (inRegular_iff _ _).mpr (Or.inl ((inR0_iff _ _).mpr ⟨b - 1, rfl, rfl⟩)),
          hmul, by simp; omega, by simp; omega, ?_⟩
        have heq := equiv_mid_XX_singleX (a := 0) (m := a - 1) (b := b) (by omega) (by omega)
        simpa [show a - 1 - 1 = a - 2 by omega] using heq
      · have ha2' : ((a - 2 : ℕ) : ZMod 10) = (a : ZMod 10) - 2 := by
          exact_mod_cast Nat.cast_sub ha
        have hb1' : ((b - 1 : ℕ) : ZMod 10) = (b : ZMod 10) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
        rw [← ha2'] at hmod
        rw [← hb1'] at hmul
        have hmod1 : (a - 2) % 10 = 1 := mod_ten_of_zmod_eq (by omega) hmod
        refine ⟨[true] ++ emptyBoard (a - 1) ++ [true, true] ++ emptyBoard b,
          step_betweenX_zero_left_adj_left ha,
          singleX 0 (a - 2), emptyBoard (b - 1), -1, chi1 ((b - 1 : ℕ) : ZMod 10),
          Or.inr rfl, chi1_eq_one_or_neg_one _,
          (inRegular_iff _ _).mpr (Or.inr (Or.inr ((inRStar_iff _ _).mpr
            (Or.inr ⟨rfl, a - 2, Or.inl ⟨hmod1, Or.inl rfl⟩⟩)))),
          (inRegular_iff _ _).mpr (Or.inl ((inR0_iff _ _).mpr ⟨b - 1, rfl, rfl⟩)),
          hmul, by simp; omega, by simp; omega, ?_⟩
        have heq := equiv_mid_XX_singleX (a := 0) (m := a - 1) (b := b) (by omega) (by omega)
        simpa [show a - 1 - 1 = a - 2 by omega] using heq
      · have ha2' : ((a - 2 : ℕ) : ZMod 10) = (a : ZMod 10) - 2 := by
          exact_mod_cast Nat.cast_sub ha
        have hb1' : ((b - 1 : ℕ) : ZMod 10) = (b : ZMod 10) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
        rw [← ha2'] at hmod
        rw [← hb1'] at hmul
        have hmod6 : (a - 2) % 10 = 6 := mod_ten_of_zmod_eq (by omega) hmod
        refine ⟨[true] ++ emptyBoard (a - 1) ++ [true, true] ++ emptyBoard b,
          step_betweenX_zero_left_adj_left ha,
          singleX 0 (a - 2), emptyBoard (b - 1), 1, chi1 ((b - 1 : ℕ) : ZMod 10),
          Or.inl rfl, chi1_eq_one_or_neg_one _,
          (inRegular_iff _ _).mpr (Or.inr (Or.inr ((inRStar_iff _ _).mpr
            (Or.inl ⟨rfl, a - 2, Or.inl ⟨hmod6, Or.inl rfl⟩⟩)))),
          (inRegular_iff _ _).mpr (Or.inl ((inR0_iff _ _).mpr ⟨b - 1, rfl, rfl⟩)),
          hmul, by simp; omega, by simp; omega, ?_⟩
        have heq := equiv_mid_XX_singleX (a := 0) (m := a - 1) (b := b) (by omega) (by omega)
        simpa [show a - 1 - 1 = a - 2 by omega] using heq

/-- Symmetric right-end interior move reply for single-end states in $R_s^*$. -/
theorem lem_Rs_normal_single_right {s : ℤ} {m a b : ℕ}
    (hs : (s = 1 ∧ m % 10 = 6) ∨ (s = -1 ∧ m % 10 = 1))
    (hsum : a + b + 1 = m) (hb : 2 ≤ b) :
    ∃ v : Board, Step (betweenX a b 0) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < m ∧ emptyCount v₂ < m ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  obtain ⟨v, hstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hlt1, hlt2, heq⟩ :=
    lem_Rs_normal_single hs (by omega : b + a + 1 = m) hb
  have hrev := step_reverse hstep
  rw [betweenX_reverse] at hrev
  exact ⟨v.reverse, hrev, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hlt1, hlt2,
    (equiv_reverse v).trans heq⟩

/-- Distance-$\ge 3$ interior move reply for double-end states in $R_s^*$ (`lem:Rs_normal`,
Table 2). -/
theorem lem_Rs_normal_between {s : ℤ} {m a b : ℕ}
    (hs : (s = 1 ∧ m % 10 = 4) ∨ (s = -1 ∧ m % 10 = 9))
    (hsum : a + b + 1 = m) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ v : Board, Step ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b ++ [true]) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < m ∧ emptyCount v₂ < m ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  have hzmod : (s = 1 ∧ (a : ZMod 10) + (b : ZMod 10) + 1 = 4) ∨
      (s = -1 ∧ (a : ZMod 10) + (b : ZMod 10) + 1 = 9) := by
    have hcast : (a : ZMod 10) + (b : ZMod 10) + 1 = (m : ZMod 10) := by
      simpa using congrArg (Nat.cast (R := ZMod 10)) hsum
    rw [hcast, ← ZMod.natCast_mod m 10]
    rcases hs with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
    · exact Or.inl ⟨rfl, by rw [hmod]; rfl⟩
    · exact Or.inr ⟨rfl, by rw [hmod]; rfl⟩
  rcases zmod_between_normal_choice (a : ZMod 10) (b : ZMod 10) s hzmod with
      ⟨hne1, hne2, hmul⟩ | ⟨hne1, hne2, hmul⟩
  · have ha1 : ((a - 1 : ℕ) : ZMod 10) = (a : ZMod 10) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
    have hb2 : ((b - 2 : ℕ) : ZMod 10) = (b : ZMod 10) - 2 := by
      exact_mod_cast Nat.cast_sub hb
    rw [← ha1] at hne1 hmul
    rw [← hb2] at hne2 hmul
    have hs1 : chi2 ((a - 1 : ℕ) : ZMod 10) = 1 ∨ chi2 ((a - 1 : ℕ) : ZMod 10) = -1 :=
      (chi2_eq_zero_or_one_or_neg_one _).resolve_left hne1
    have hs2 : chi2 ((b - 2 : ℕ) : ZMod 10) = 1 ∨ chi2 ((b - 2 : ℕ) : ZMod 10) = -1 :=
      (chi2_eq_zero_or_one_or_neg_one _).resolve_left hne2
    refine ⟨[true] ++ emptyBoard a ++ [true, true] ++ emptyBoard (b - 1) ++ [true],
      step_X_a_X_b_X_adj_right (by omega) hb,
      singleX 0 (a - 1), singleX (b - 2) 0,
      chi2 ((a - 1 : ℕ) : ZMod 10), chi2 ((b - 2 : ℕ) : ZMod 10), hs1, hs2,
      (inRegular_iff _ _).mpr (Or.inr (Or.inl ((inR1_iff _ _).mpr
        ⟨0, a - 1, rfl, by simp [show chi2 (0 : ZMod 10) = 1 by decide]⟩))),
      (inRegular_iff _ _).mpr (Or.inr (Or.inl ((inR1_iff _ _).mpr
        ⟨b - 2, 0, rfl, by simp [show chi2 (0 : ZMod 10) = 1 by decide]⟩))),
      hmul, by simp; omega, by simp; omega, ?_⟩
    have heq := equiv_X_mid_XX_X (a := a) (b := b - 1) (by omega) (by omega)
    simpa [List.append_assoc, show b - 1 - 1 = b - 2 by omega] using heq
  · have ha2 : ((a - 2 : ℕ) : ZMod 10) = (a : ZMod 10) - 2 := by
      exact_mod_cast Nat.cast_sub ha
    have hb1 : ((b - 1 : ℕ) : ZMod 10) = (b : ZMod 10) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
    rw [← ha2] at hne1 hmul
    rw [← hb1] at hne2 hmul
    have hs1 : chi2 ((a - 2 : ℕ) : ZMod 10) = 1 ∨ chi2 ((a - 2 : ℕ) : ZMod 10) = -1 :=
      (chi2_eq_zero_or_one_or_neg_one _).resolve_left hne1
    have hs2 : chi2 ((b - 1 : ℕ) : ZMod 10) = 1 ∨ chi2 ((b - 1 : ℕ) : ZMod 10) = -1 :=
      (chi2_eq_zero_or_one_or_neg_one _).resolve_left hne2
    refine ⟨[true] ++ emptyBoard (a - 1) ++ [true, true] ++ emptyBoard b ++ [true],
      step_X_a_X_b_X_adj_left ha (by omega),
      singleX 0 (a - 2), singleX (b - 1) 0,
      chi2 ((a - 2 : ℕ) : ZMod 10), chi2 ((b - 1 : ℕ) : ZMod 10), hs1, hs2,
      (inRegular_iff _ _).mpr (Or.inr (Or.inl ((inR1_iff _ _).mpr
        ⟨0, a - 2, rfl, by simp [show chi2 (0 : ZMod 10) = 1 by decide]⟩))),
      (inRegular_iff _ _).mpr (Or.inr (Or.inl ((inR1_iff _ _).mpr
        ⟨b - 1, 0, rfl, by simp [show chi2 (0 : ZMod 10) = 1 by decide]⟩))),
      hmul, by simp; omega, by simp; omega, ?_⟩
    have heq := equiv_X_mid_XX_X (a := a - 1) (b := b) (by omega) (by omega)
    simpa [List.append_assoc, show a - 1 - 1 = a - 2 by omega] using heq

private theorem inRegular_of_inR0_or_inR1 {s : ℤ} {r : Board}
    (h : InR0 s r ∨ InR1 s r) : InRegular s r := by
  rw [inRegular_iff]
  exact h.elim Or.inl (fun h1 ↦ Or.inr (Or.inl h1))

/-- Proactive move from any exceptional boundary state $w \in R_s^*$ transitions directly to a
board Conway-equivalent to a strictly smaller regular board of parity $-s$. -/
theorem lem_Rs_proactive {s : ℤ} {w : Board} (hw : InRStar s w) :
    ∃ u : Board, Step w u ∧
      ∃ r : Board, InRegular (-s) r ∧ emptyCount r < emptyCount w ∧
        (treblecrossGame u).Equiv (treblecrossGame r) := by
  rw [inRStar_iff] at hw
  rcases hw with ⟨rfl, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩ |
      ⟨rfl, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩
  · have ha1 : 1 ≤ a := by omega
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_single (Or.inl ⟨rfl, ha⟩)
    refine ⟨[true, true] ++ emptyBoard (a - 1), ?_,
      r, inRegular_of_inR0_or_inR1 hr, by simpa using hlt, heq⟩
    simpa [singleX, betweenX] using
      step_singleX_right (a := 0) (b₁ := 0) (b₂ := a - 1) (b := a) (by omega)
  · have ha1 : 1 ≤ a := by omega
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_single_right (Or.inl ⟨rfl, ha⟩)
    refine ⟨emptyBoard (a - 1) ++ [true, true], ?_,
      r, inRegular_of_inR0_or_inR1 hr, by simpa using hlt, heq⟩
    simpa [singleX, betweenX, List.append_assoc] using
      step_singleX_left (a₁ := a - 1) (a₂ := 0) (a := a) (b := 0) (by omega)
  · have ha4 : 4 ≤ a := by omega
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_between (Or.inl ⟨rfl, ha⟩)
    refine ⟨[true, true] ++ emptyBoard (a - 1) ++ [true], ?_,
      r, (inRegular_iff (-1) r).mpr (Or.inr (Or.inl hr)),
      by simpa [List.append_assoc] using hlt, heq⟩
    have hstep := (step_betweenX_ends_iff a ([true, true] ++ emptyBoard (a - 1) ++ [true])).mpr
      ⟨0, a - 1, by omega, Or.inr (by omega), by simp⟩
    simpa [betweenX, List.append_assoc] using hstep
  · have ha1 : 1 ≤ a := by omega
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_single (Or.inr ⟨rfl, ha⟩)
    refine ⟨[true, true] ++ emptyBoard (a - 1), ?_,
      r, inRegular_of_inR0_or_inR1 hr, by simpa using hlt, heq⟩
    simpa [singleX, betweenX] using
      step_singleX_right (a := 0) (b₁ := 0) (b₂ := a - 1) (b := a) (by omega)
  · have ha1 : 1 ≤ a := by omega
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_single_right (Or.inr ⟨rfl, ha⟩)
    refine ⟨emptyBoard (a - 1) ++ [true, true], ?_,
      r, inRegular_of_inR0_or_inR1 hr, by simpa using hlt, heq⟩
    simpa [singleX, betweenX, List.append_assoc] using
      step_singleX_left (a₁ := a - 1) (a₂ := 0) (a := a) (b := 0) (by omega)
  · have ha9 : 9 ≤ a := by omega
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_between (Or.inr ⟨rfl, ha⟩)
    refine ⟨[true, true] ++ emptyBoard (a - 1) ++ [true], ?_,
      r, (inRegular_iff (- -1) r).mpr (Or.inr (Or.inl hr)),
      by simpa [List.append_assoc] using hlt, heq⟩
    have hstep := (step_betweenX_ends_iff a ([true, true] ++ emptyBoard (a - 1) ++ [true])).mpr
      ⟨0, a - 1, by omega, Or.inr (by omega), by simp⟩
    simpa [betweenX, List.append_assoc] using hstep

private theorem lem_Rs_reduce_single {s : ℤ} {a : ℕ} {w' : Board}
    (hs : (s = 1 ∧ a % 10 = 6) ∨ (s = -1 ∧ a % 10 = 1))
    (hadj : IsAdjacentMove ([true] ++ emptyBoard a) w') :
    ∃ r : Board, InRegular (-s) r ∧ emptyCount r < a ∧
      (treblecrossGame w').Equiv (treblecrossGame r) := by
  have hstep : Step (singleX 0 a) w' := step_of_isAdjacentMove hadj
  rcases (step_singleX_iff 0 a w').mp hstep with ⟨a₁, a₂, ha, _⟩ | ⟨b₁, b₂, hb, rfl⟩
  · omega
  · have hb0 : b₁ = 0 := (isAdjacentMove_singleX_zero_iff hb hstep).mp hadj
    subst hb0
    have hb2 : b₂ = a - 1 := by omega
    subst hb2
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_single hs
    refine ⟨r, inRegular_of_inR0_or_inR1 hr, hlt, ?_⟩
    simpa [betweenX] using heq

private theorem lem_Rs_reduce_between {s : ℤ} {a : ℕ} {w' : Board}
    (hs : (s = 1 ∧ a % 10 = 4) ∨ (s = -1 ∧ a % 10 = 9))
    (hadj : IsAdjacentMove ([true] ++ emptyBoard a ++ [true]) w') :
    ∃ r : Board, InRegular (-s) r ∧ emptyCount r < a ∧
      (treblecrossGame w').Equiv (treblecrossGame r) := by
  have hstep : Step (betweenX 0 a 0) w' := by simpa [betweenX] using step_of_isAdjacentMove hadj
  rcases (step_betweenX_ends_iff a w').mp hstep with ⟨m₁, m₂, hm, _, rfl⟩
  have hadj' : IsAdjacentMove (betweenX 0 a 0)
      ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true]) := by
    simpa [betweenX] using hadj
  rcases (isAdjacentMove_betweenX_ends_iff hm hstep).mp hadj' with rfl | rfl
  · have hm2 : m₂ = a - 1 := by omega
    subst hm2
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_between hs
    refine ⟨r, (inRegular_iff (-s) r).mpr (Or.inr (Or.inl hr)), hlt, ?_⟩
    simpa [List.append_assoc] using heq
  · have hm1 : m₁ = a - 1 := by omega
    subst hm1
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_dist1_between_right hs
    refine ⟨r, (inRegular_iff (-s) r).mpr (Or.inr (Or.inl hr)), hlt, ?_⟩
    simpa [List.append_assoc] using heq

/-- **Lemma (`lem:Rs_reduce`)** (`mainthm.tex`, Subsection 4.5, lines 277–280): if the Next
Player makes an adjacent move from an exceptional boundary state $w \in R_s^*$, the resulting
position $w'$ reduces directly to a strictly smaller regular position $r \in R_{-s}$. -/
theorem lem_Rs_reduce {s : ℤ} {w w' : Board} (hw : InRStar s w) (hadj : IsAdjacentMove w w') :
    ∃ r : Board, InRegular (-s) r ∧ emptyCount r < emptyCount w ∧
      (treblecrossGame w').Equiv (treblecrossGame r) := by
  rw [inRStar_iff] at hw
  rcases hw with ⟨rfl, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩ |
      ⟨rfl, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩
  · simpa using lem_Rs_reduce_single (Or.inl ⟨rfl, ha⟩) hadj
  · have hadj' := isAdjacentMove_reverse hadj
    have hlist : (emptyBoard a ++ [true]).reverse = [true] ++ emptyBoard a := by simp
    rw [hlist] at hadj'
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_single (Or.inl ⟨rfl, ha⟩) hadj'
    exact ⟨r, hr, by simpa using hlt, (equiv_reverse w').symm.trans heq⟩
  · simpa [List.append_assoc] using lem_Rs_reduce_between (Or.inl ⟨rfl, ha⟩) hadj
  · simpa using lem_Rs_reduce_single (Or.inr ⟨rfl, ha⟩) hadj
  · have hadj' := isAdjacentMove_reverse hadj
    have hlist : (emptyBoard a ++ [true]).reverse = [true] ++ emptyBoard a := by simp
    rw [hlist] at hadj'
    obtain ⟨r, hr, hlt, heq⟩ := lem_Rs_reduce_single (Or.inr ⟨rfl, ha⟩) hadj'
    exact ⟨r, hr, by simpa using hlt, (equiv_reverse w').symm.trans heq⟩
  · simpa [List.append_assoc] using lem_Rs_reduce_between (Or.inr ⟨rfl, ha⟩) hadj

private theorem lem_Rs_normal_single_all {s : ℤ} {a : ℕ} {w' : Board}
    (hs : (s = 1 ∧ a % 10 = 6) ∨ (s = -1 ∧ a % 10 = 1))
    (hstep : Step ([true] ++ emptyBoard a) w')
    (hnadj : ¬ IsAdjacentMove ([true] ++ emptyBoard a) w') :
    ∃ v : Board, Step w' v ∧
      ∃ ps : List (ℤ × Board),
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧ emptyCount p.2 < a) ∧
        (ps.map Prod.fst).prod = s ∧
        (treblecrossGame v).Equiv (sumGame (ps.map Prod.snd)) := by
  have hs_pm : s = 1 ∨ s = -1 := hs.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hstep' : Step (singleX 0 a) w' := hstep
  rcases (step_singleX_iff 0 a w').mp hstep' with ⟨a₁, a₂, ha, _⟩ | ⟨b₁, b₂, hb, rfl⟩
  · omega
  · have hb0 : b₁ ≠ 0 := by
      intro hb0
      exact hnadj ((isAdjacentMove_singleX_zero_iff hb hstep').mpr hb0)
    by_cases hb1 : b₁ = 1
    · subst hb1
      have ha2 : 2 ≤ a := by omega
      have hb2 : b₂ = a - 2 := by omega
      subst hb2
      obtain ⟨v, hvstep, r, hr, hlt, heq⟩ := lem_Rs_reduce_dist2_single hs ha2
      refine ⟨v, ?_, [(s, r)], ?_, mul_one s, ?_⟩
      · simpa [betweenX, emptyBoard_one, List.append_assoc] using hvstep
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨hs_pm, (inRegular_iff s r).mpr (Or.inl hr), hlt⟩
      · exact heq.trans (equiv_sumGame_singleton r)
    · have hbge2 : 2 ≤ b₁ := by omega
      obtain ⟨v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hlt1, hlt2, heq⟩ :=
        lem_Rs_normal_single hs hb hbge2
      refine ⟨v, hvstep, [(s₁, v₁), (s₂, v₂)], ?_, ?_,
        heq.trans (add_equiv_sumGame_pair v₁ v₂)⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hs1, hv1, hlt1⟩
        · rw [List.mem_singleton] at hp'
          subst hp'
          exact ⟨hs2, hv2, hlt2⟩
      · simp [hprod]

private theorem lem_Rs_normal_between_all {s : ℤ} {a : ℕ} {w' : Board}
    (hs : (s = 1 ∧ a % 10 = 4) ∨ (s = -1 ∧ a % 10 = 9))
    (hstep : Step ([true] ++ emptyBoard a ++ [true]) w')
    (hnadj : ¬ IsAdjacentMove ([true] ++ emptyBoard a ++ [true]) w') :
    ∃ v : Board, Step w' v ∧
      ∃ ps : List (ℤ × Board),
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧ emptyCount p.2 < a) ∧
        (ps.map Prod.fst).prod = s ∧
        (treblecrossGame v).Equiv (sumGame (ps.map Prod.snd)) := by
  have hs_pm : s = 1 ∨ s = -1 := hs.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hstep' : Step (betweenX 0 a 0) w' := by simpa [betweenX] using hstep
  rcases (step_betweenX_ends_iff a w').mp hstep' with ⟨m₁, m₂, hm, _, rfl⟩
  have hnadj' : ¬ IsAdjacentMove (betweenX 0 a 0)
      ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true]) := by
    simpa [betweenX] using hnadj
  have hne : m₁ ≠ 0 ∧ m₂ ≠ 0 := by
    have hnot := (isAdjacentMove_betweenX_ends_iff hm hstep').not.mp hnadj'
    exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
  by_cases hm11 : m₁ = 1
  · subst hm11
    have hm2 : m₂ = a - 2 := by omega
    subst hm2
    obtain ⟨v, hvstep, r, hr, hlt, heq⟩ := lem_Rs_reduce_dist2_between hs
    refine ⟨v, ?_, [(s, r)], ?_, mul_one s, ?_⟩
    · simpa [emptyBoard_one, List.append_assoc] using hvstep
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hs_pm, (inRegular_iff s r).mpr (Or.inr (Or.inl hr)), hlt⟩
    · exact heq.trans (equiv_sumGame_singleton r)
  · by_cases hm21 : m₂ = 1
    · subst hm21
      have hm1 : m₁ = a - 2 := by omega
      subst hm1
      obtain ⟨v, hvstep, r, hr, hlt, heq⟩ := lem_Rs_reduce_dist2_between_right hs
      refine ⟨v, ?_, [(s, r)], ?_, mul_one s, ?_⟩
      · simpa [emptyBoard_one, List.append_assoc] using hvstep
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨hs_pm, (inRegular_iff s r).mpr (Or.inr (Or.inl hr)), hlt⟩
      · exact heq.trans (equiv_sumGame_singleton r)
    · have hm12 : 2 ≤ m₁ := by omega
      have hm22 : 2 ≤ m₂ := by omega
      obtain ⟨v, hvstep, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hlt1, hlt2, heq⟩ :=
        lem_Rs_normal_between hs hm hm12 hm22
      refine ⟨v, hvstep, [(s₁, v₁), (s₂, v₂)], ?_, ?_,
        heq.trans (add_equiv_sumGame_pair v₁ v₂)⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hs1, hv1, hlt1⟩
        · rw [List.mem_singleton] at hp'
          subst hp'
          exact ⟨hs2, hv2, hlt2⟩
      · simp [hprod]

/-- **Lemma (`lem:Rs_normal`)** (`mainthm.tex`, Subsection 4.5, lines 296–299): if the Next Player
makes an interior move (distance at least two, i.e. `¬ IsAdjacentMove w w'`) from an
exceptional boundary state $w \in R_s^*$, the responding player has a reply `Step w' v`
decomposing into a disjunctive sum of strictly smaller regular positions of total parity $s$
(covering both distance-$2$ moves and distance-$\ge 3$ moves from Tables `tab:exceptional6` and
`tab:exceptional4X`). -/
theorem lem_Rs_normal {s : ℤ} {w w' : Board} (hw : InRStar s w) (hstep : Step w w')
    (hnadj : ¬ IsAdjacentMove w w') :
    ∃ v : Board, Step w' v ∧
      ∃ ps : List (ℤ × Board),
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
          emptyCount p.2 < emptyCount w) ∧
        (ps.map Prod.fst).prod = s ∧
        (treblecrossGame v).Equiv (sumGame (ps.map Prod.snd)) := by
  rw [inRStar_iff] at hw
  rcases hw with ⟨rfl, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩ |
      ⟨rfl, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩
  · simpa using lem_Rs_normal_single_all (Or.inl ⟨rfl, ha⟩) hstep hnadj
  · have hrev := step_reverse hstep
    have hnadj' : ¬ IsAdjacentMove ([true] ++ emptyBoard a) w'.reverse := by
      intro hadj
      exact hnadj ((isAdjacentMove_reverse_iff _ _).mp (by simpa using hadj))
    have hlist : (emptyBoard a ++ [true]).reverse = [true] ++ emptyBoard a := by simp
    rw [hlist] at hrev
    obtain ⟨v, hvstep, ps, hps, hprod, heq⟩ :=
      lem_Rs_normal_single_all (Or.inl ⟨rfl, ha⟩) hrev hnadj'
    exact ⟨v.reverse, by simpa using step_reverse hvstep, ps, by simpa using hps, hprod,
      (equiv_reverse v).trans heq⟩
  · simpa [List.append_assoc] using lem_Rs_normal_between_all (Or.inl ⟨rfl, ha⟩) hstep hnadj
  · simpa using lem_Rs_normal_single_all (Or.inr ⟨rfl, ha⟩) hstep hnadj
  · have hrev := step_reverse hstep
    have hnadj' : ¬ IsAdjacentMove ([true] ++ emptyBoard a) w'.reverse := by
      intro hadj
      exact hnadj ((isAdjacentMove_reverse_iff _ _).mp (by simpa using hadj))
    have hlist : (emptyBoard a ++ [true]).reverse = [true] ++ emptyBoard a := by simp
    rw [hlist] at hrev
    obtain ⟨v, hvstep, ps, hps, hprod, heq⟩ :=
      lem_Rs_normal_single_all (Or.inr ⟨rfl, ha⟩) hrev hnadj'
    exact ⟨v.reverse, by simpa using step_reverse hvstep, ps, by simpa using hps, hprod,
      (equiv_reverse v).trans heq⟩
  · simpa [List.append_assoc] using lem_Rs_normal_between_all (Or.inr ⟨rfl, ha⟩) hstep hnadj

/-- Unified reactive reduction for any move `Step w w'` from an exceptional boundary state
$w \in R_s^*$: either `w'` already reduces to $R_{-s}$ (`lem_Rs_reduce`, adjacent move), or
there exists a reply `Step w' v` decomposing into a sum of strictly smaller regular positions of
total parity $s$ (`lem_Rs_normal`, interior move at distance at least two). -/
theorem lem_Rs_reactive {s : ℤ} {w w' : Board} (hw : InRStar s w) (hstep : Step w w') :
    (∃ r : Board, InRegular (-s) r ∧ emptyCount r < emptyCount w ∧
      (treblecrossGame w').Equiv (treblecrossGame r)) ∨
    (∃ v : Board, Step w' v ∧
      ∃ ps : List (ℤ × Board),
        (∀ p ∈ ps, (p.1 = 1 ∨ p.1 = -1) ∧ InRegular p.1 p.2 ∧
          emptyCount p.2 < emptyCount w) ∧
        (ps.map Prod.fst).prod = s ∧
        (treblecrossGame v).Equiv (sumGame (ps.map Prod.snd))) := by
  by_cases hadj : IsAdjacentMove w w'
  · exact Or.inl (lem_Rs_reduce hw hadj)
  · exact Or.inr (lem_Rs_normal hw hstep hadj)

end Papers.arxiv_2604_16759
