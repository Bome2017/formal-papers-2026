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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Empty-Board and Single-Piece Reduction Lemmas

This module formalizes the reduction and outbound-move lemmas for empty boards $R_s^{(0)}$ and
general single-piece boards $R_s^{(1)}$ from Section 4 (Subsections 4.3 and 4.4) of
*A Weak Solution of Inverse Treblecross* (`arXiv:2604.16759v2`).

## Main declarations

- `Papers.«arxiv-2604.16759».lem_R0_normal`: interior reply decomposing `[a_1 X a_2]` into two
  smaller empty boards in $R^{(0)}$ with matching parity product.
- `Papers.«arxiv-2604.16759».lem_R0_border`, `Papers.«arxiv-2604.16759».lem_R0_border_right`:
  boundary replies on `[X (a - 1)]` and `[(a - 1) X]` into smaller regular positions.
- `Papers.«arxiv-2604.16759».lem_R0_reduce`: outbound move from any non-empty `[a]` in
  $R_s^{(0)}$ to $R_{-s}^{(1)} \cup R_{-s}^*$.
- `Papers.«arxiv-2604.16759».lem_R1_reduce`, `Papers.«arxiv-2604.16759».lem_R1_reduce_left`:
  adjacent moves (`b_1 = 0` or `a_2 = 0`) from $R_s^{(1)}$ decompose immediately into
  $R_{-s}$-parity sums.
- `Papers.«arxiv-2604.16759».lem_R1_dist2`, `Papers.«arxiv-2604.16759».lem_R1_dist2_left`:
  distance-2 moves (`b_1 = 1` or `a_2 = 1`) from $R_s^{(1)}$ either reduce to parity `-s`
  (for `b = 2` or `a = 2`) or admit an adjacent reply reducing to parity `s` (for `3 ≤ b` or
  `3 ≤ a`).
- `Papers.«arxiv-2604.16759».lem_R1_normal`, `Papers.«arxiv-2604.16759».lem_R1_normal_left`:
  interior-move replies on `[a X b_1 X b_2]` and `[a_1 X a_2 X b]` preserving parity.
- `Papers.«arxiv-2604.16759».lem_R1_border`, `Papers.«arxiv-2604.16759».lem_R1_border_left`:
  boundary-move replies on `[a X (b - 1) X]` and `[X (a - 1) X b]` preserving parity.

## Source correspondence

- `mainthm.tex` (Section 4, Subsections 4.3–4.4, lines 113–269): `lem:R0_border`, `lem:R0_normal`,
  `lem:R0_reduce`, `lem:R1_reduce`, `lem:R1_dist2`, `lem:R1_normal`, `lem:R1_border`.
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Private Helpers for Regular Classes, FEN Injectivity, `ZMod 10`, and Validity -/

private theorem inR0_emptyBoard {s : ℤ} {a : ℕ} (h : chi1 (a : ZMod 10) = s) :
    InR0 s (emptyBoard a) :=
  (inR0_iff _ _).mpr ⟨a, rfl, h⟩

private theorem inR1_singleX {s : ℤ} {a b : ℕ}
    (h : chi2 (a : ZMod 10) * chi2 (b : ZMod 10) = s) :
    InR1 s (singleX a b) :=
  (inR1_iff _ _).mpr ⟨a, b, rfl, h⟩

private theorem inRStar_singleX_zero {s : ℤ} {b : ℕ}
    (h : (s = 1 ∧ b % 10 = 6) ∨ (s = -1 ∧ b % 10 = 1)) :
    InRStar s (singleX 0 b) := by
  rw [inRStar_iff]
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact Or.inl ⟨rfl, b, Or.inl ⟨hb, Or.inl (singleX_zero_left b)⟩⟩
  · exact Or.inr ⟨rfl, b, Or.inl ⟨hb, Or.inl (singleX_zero_left b)⟩⟩

private theorem inRStar_betweenX_zero {s : ℤ} {m : ℕ}
    (h : (s = 1 ∧ m % 10 = 4) ∨ (s = -1 ∧ m % 10 = 9)) :
    InRStar s (betweenX 0 m 0) := by
  rw [inRStar_iff]
  rcases h with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · exact Or.inl ⟨rfl, m, Or.inr ⟨hm, betweenX_ends_zero m⟩⟩
  · exact Or.inr ⟨rfl, m, Or.inr ⟨hm, betweenX_ends_zero m⟩⟩

private theorem inRegular_of_inR0 {s : ℤ} {w : Board} (h : InR0 s w) : InRegular s w :=
  (inRegular_iff _ _).mpr (Or.inl h)

private theorem inRegular_of_inR1 {s : ℤ} {w : Board} (h : InR1 s w) : InRegular s w :=
  (inRegular_iff _ _).mpr (Or.inr (Or.inl h))

private theorem inRegular_of_inRStar {s : ℤ} {w : Board} (h : InRStar s w) : InRegular s w :=
  (inRegular_iff _ _).mpr (Or.inr (Or.inr h))

private theorem emptyBoard_inj {a b : ℕ} (h : emptyBoard a = emptyBoard b) : a = b := by
  simpa using congrArg List.length h

private theorem singleX_inj {a₁ b₁ a₂ b₂ : ℕ} (h : singleX a₁ b₁ = singleX a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero =>
      simp only [singleX_zero_left, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      exact ⟨rfl, emptyBoard_inj h⟩
    | succ k =>
      simp [singleX, emptyBoard, List.replicate_succ] at h
  | succ k₁ ih =>
    cases a₂ with
    | zero =>
      simp [singleX, emptyBoard, List.replicate_succ] at h
    | succ k₂ =>
      simp only [singleX, emptyBoard, List.replicate_succ, List.cons_append,
        List.cons.injEq, true_and] at h
      obtain ⟨ha, hb⟩ := ih h
      exact ⟨congrArg Nat.succ ha, hb⟩

private theorem emptyCount_reverse (w : Board) : emptyCount w.reverse = emptyCount w := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    rw [List.reverse_cons, emptyCount_append, ih, emptyCount_cons, emptyCount_cons,
      emptyCount_nil]
    omega

private theorem inR0_emptyBoard_val {s : ℤ} {a : ℕ} (ha : InR0 s (emptyBoard a)) :
    chi1 (a : ZMod 10) = s := by
  rw [inR0_iff] at ha
  rcases ha with ⟨a', haeq, rfl⟩
  rw [emptyBoard_inj haeq]

private theorem chi1_neg_one_eq_zero : chi1 ((1 : ZMod 10) - 2) = chi1 (0 : ZMod 10) := by
  decide

private theorem chi1_sub_three_cases (x : ZMod 10) :
    chi1 (x - 3) = chi1 x ∨ chi2 0 * chi2 (x - 3) = chi1 x := by
  fin_cases x <;> decide

private theorem chi2_eq_pm_one_of_ne_zero {x : ZMod 10} (hx : chi2 x ≠ 0) :
    chi2 x = 1 ∨ chi2 x = -1 := by
  rcases chi2_eq_zero_or_one_or_neg_one x with h | h | h
  · exact absurd h hx
  · exact Or.inl h
  · exact Or.inr h

private theorem chi2_ne_zero_val (x : ZMod 10) (hx : chi2 x ≠ 0) :
    x.val = 0 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 7 ∨ x.val = 8 := by
  fin_cases x <;> first | exact absurd rfl hx | decide

private theorem chi2_ne_zero_mod {n : ℕ} (hn : chi2 (n : ZMod 10) ≠ 0) :
    n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 8 := by
  have h := chi2_ne_zero_val (n : ZMod 10) hn
  rwa [ZMod.val_natCast] at h

private theorem chi2_normal_cases (x y : ZMod 10) (h : chi2 (x + y + 1) ≠ 0) :
    (chi2 (x - 2) * chi1 (y - 1) = chi2 (x + y + 1) ∧ chi2 (x - 2) ≠ 0) ∨
    (chi2 (x - 1) * chi1 (y - 2) = chi2 (x + y + 1) ∧ chi2 (x - 1) ≠ 0) := by
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl h | decide

private theorem inR1_singleX_params {s : ℤ} {a b : ℕ} (hs : s = 1 ∨ s = -1)
    (hr : InR1 s (singleX a b)) :
    chi2 (a : ZMod 10) * chi2 (b : ZMod 10) = s ∧
      chi2 (a : ZMod 10) ≠ 0 ∧ chi2 (b : ZMod 10) ≠ 0 := by
  rw [inR1_iff] at hr
  rcases hr with ⟨a', b', heq, hs'⟩
  obtain ⟨rfl, rfl⟩ := singleX_inj heq
  have hne : s ≠ 0 := by rcases hs with rfl | rfl <;> omega
  refine ⟨hs', fun ha ↦ hne ?_, fun hb ↦ hne ?_⟩
  · simpa [ha] using hs'.symm
  · simpa [hb] using hs'.symm

private theorem inRegular_singleX_zero_sub_two {b : ℕ} (hb : 2 ≤ b)
    (hchi : chi2 (b : ZMod 10) ≠ 0) :
    InRegular (-chi2 (b : ZMod 10)) (singleX 0 (b - 2)) := by
  rcases chi2_ne_zero_mod hchi with hmod | hmod | hmod | hmod | hmod | hmod
  · refine inRegular_of_inR1 (inR1_singleX ?_)
    rw [chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 2), show (b - 2) % 10 = 8 by omega]
    decide
  · refine inRegular_of_inR1 (inR1_singleX ?_)
    rw [chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 2), show (b - 2) % 10 = 0 by omega]
    decide
  · rw [chi2_natCast_mod b, hmod, show -chi2 ((3 : ℕ) : ZMod 10) = -1 by decide]
    exact inRegular_of_inRStar (inRStar_singleX_zero (Or.inr ⟨rfl, by omega⟩))
  · refine inRegular_of_inR1 (inR1_singleX ?_)
    rw [chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 2), show (b - 2) % 10 = 3 by omega]
    decide
  · refine inRegular_of_inR1 (inR1_singleX ?_)
    rw [chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 2), show (b - 2) % 10 = 5 by omega]
    decide
  · rw [chi2_natCast_mod b, hmod, show -chi2 ((8 : ℕ) : ZMod 10) = 1 by decide]
    exact inRegular_of_inRStar (inRStar_singleX_zero (Or.inl ⟨rfl, by omega⟩))

private theorem isValidBoard_mid_XX_singleX {a m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) :
    IsValidBoard (emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++
      emptyBoard 0 ++ [true] ++ emptyBoard b) := by
  have hlist : emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++ emptyBoard 0 ++ [true] ++
      emptyBoard b =
      singleX a (m - 1) ++ [false, true, true, false] ++ emptyBoard (b - 1) := by
    rw [emptyBoard_pred_succ hm, emptyBoard_pred_cons hb]
    simp [singleX, List.append_assoc]
  rw [hlist, isValidBoard_iff, hasThreeInARow_append_1XX1_append]
  rintro (h | h)
  · exact isValidBoard_singleX a (m - 1) h
  · exact isValidBoard_emptyBoard (b - 1) h

private theorem isValidBoard_mid_XX_zero {a m : ℕ} (hm : 1 ≤ m) :
    IsValidBoard (emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++
      emptyBoard 0 ++ [true] ++ emptyBoard 0) := by
  rw [isValidBoard_iff, ← hasThreeInARow_reverse]
  have hrev : (emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++ emptyBoard 0 ++
      [true] ++ emptyBoard 0).reverse = [true, true, false] ++ singleX (m - 1) a := by
    rw [emptyBoard_pred_succ hm]
    simp [singleX, List.append_assoc]
  rw [hrev, hasThreeInARow_XX1_append]
  exact isValidBoard_singleX (m - 1) a

private theorem isValidBoard_singleX_XX_mid {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsValidBoard (emptyBoard a ++ [true] ++ emptyBoard 0 ++ [true] ++
      emptyBoard b ++ [true] ++ emptyBoard 0) := by
  have hlist : emptyBoard a ++ [true] ++ emptyBoard 0 ++ [true] ++ emptyBoard b ++ [true] ++
      emptyBoard 0 =
      emptyBoard (a - 1) ++ [false, true, true, false] ++ singleX (b - 1) 0 := by
    rw [emptyBoard_pred_succ ha, emptyBoard_pred_cons hb]
    simp [singleX, List.append_assoc]
  rw [hlist, isValidBoard_iff, hasThreeInARow_append_1XX1_append]
  rintro (h | h)
  · exact isValidBoard_emptyBoard (a - 1) h
  · exact isValidBoard_singleX (b - 1) 0 h

private theorem isValidBoard_singleX_append_X1X_XX (a m : ℕ) :
    IsValidBoard (emptyBoard a ++ [true, false, true] ++ ([true] ++ emptyBoard m)) := by
  rw [isValidBoard_iff, hasThreeInARow_append_X1X_append]
  rintro (h | h)
  · rw [← singleX_zero_right] at h
    exact isValidBoard_singleX a 0 h
  · rw [hasThreeInARow_iff] at h
    rcases h with ⟨i, hi, h0, h1, h2⟩
    have hmem (k : ℕ) (hk : k < ([true] ++ ([true] ++ emptyBoard m)).length)
        (ht : ([true] ++ ([true] ++ emptyBoard m))[k] = true) :
        k = 0 ∨ k = 1 := by
      rcases k with _ | _ | k'
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [emptyBoard] at ht
    have e0 := hmem i (by omega) h0
    have e1 := hmem (i + 1) (by omega) h1
    have e2 := hmem (i + 2) (by omega) h2
    omega

/-! ### 2. Empty Board States $R_s^{(0)}$ -/

/-- Interior-move reply on an empty board in $R_s^{(0)}$: from `[a_1 X a_2]` with
`a_1, a_2 ≥ 1`, the responding player can play adjacent to the `X` to split into two smaller
empty boards in $R_{s_1}^{(0)}$ and $R_{s_2}^{(0)}$ with `s_1 * s_2 = s`. -/
theorem lem_R0_normal {s : ℤ} {a a₁ a₂ : ℕ}
    (ha : InR0 s (emptyBoard a)) (hsum : a₁ + a₂ + 1 = a)
    (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) :
    ∃ v : Board, Step (singleX a₁ a₂) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        InR0 s₁ v₁ ∧ InR0 s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < a ∧ emptyCount v₂ < a ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  have hs : chi1 (a : ZMod 10) = s := inR0_emptyBoard_val ha
  have hcast : (a : ZMod 10) = ((a₁ : ZMod 10) - 2) + ((a₂ : ZMod 10) - 1) + 4 := by
    rw [← hsum]; push_cast; ring
  have hs2 : ((a₂ - 1 : ℕ) : ZMod 10) = (a₂ : ZMod 10) - 1 := by
    rw [Nat.cast_sub h2, Nat.cast_one]
  rcases chi1_add_add_four_cases ((a₁ : ZMod 10) - 2) ((a₂ : ZMod 10) - 1) with hL | hR
  · rw [← hcast, hs] at hL
    refine ⟨betweenX (a₁ - 1) 0 a₂, step_singleX_left (by omega), ?_⟩
    have hv : betweenX (a₁ - 1) 0 a₂ =
        emptyBoard (a₁ - 1) ++ [true, true] ++ emptyBoard a₂ := by
      simp [betweenX, List.append_assoc]
    rcases Nat.lt_or_ge a₁ 2 with ha1 | ha1
    · have ha1' : a₁ = 1 := by omega
      subst ha1'
      refine ⟨emptyBoard 0, emptyBoard (a₂ - 1), chi1 (0 : ZMod 10),
        chi1 ((a₂ - 1 : ℕ) : ZMod 10), inR0_emptyBoard rfl, inR0_emptyBoard rfl, ?_,
        by simp; omega, by simp; omega, ?_⟩
      · simpa [hs2, chi1_neg_one_eq_zero] using hL
      · rw [hv]
        simpa using (equiv_XX_emptyBoard h2).trans (equiv_emptyBoard_zero_add _)
    · have hs1 : ((a₁ - 2 : ℕ) : ZMod 10) = (a₁ : ZMod 10) - 2 := by
        rw [Nat.cast_sub ha1, Nat.cast_ofNat]
      refine ⟨emptyBoard (a₁ - 2), emptyBoard (a₂ - 1), chi1 ((a₁ - 2 : ℕ) : ZMod 10),
        chi1 ((a₂ - 1 : ℕ) : ZMod 10), inR0_emptyBoard rfl, inR0_emptyBoard rfl, ?_,
        by simp; omega, by simp; omega, ?_⟩
      · simpa [hs1, hs2] using hL
      · rw [hv]
        simpa [show (a₁ - 1) - 1 = a₁ - 2 by omega] using
          equiv_append_XX_append (by omega : 1 ≤ a₁ - 1) h2
  · rw [← hcast, hs] at hR
    have hs1 : ((a₁ - 1 : ℕ) : ZMod 10) = (a₁ : ZMod 10) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    have hshift1 : ((a₁ : ZMod 10) - 2) + 1 = (a₁ : ZMod 10) - 1 := by ring
    have hshift2 : ((a₂ : ZMod 10) - 1) - 1 = (a₂ : ZMod 10) - 2 := by ring
    rw [hshift1, hshift2] at hR
    refine ⟨betweenX a₁ 0 (a₂ - 1), step_singleX_right (by omega), ?_⟩
    have hv : betweenX a₁ 0 (a₂ - 1) =
        emptyBoard a₁ ++ [true, true] ++ emptyBoard (a₂ - 1) := by
      simp [betweenX, List.append_assoc]
    rcases Nat.lt_or_ge a₂ 2 with ha2 | ha2
    · have ha2' : a₂ = 1 := by omega
      subst ha2'
      refine ⟨emptyBoard (a₁ - 1), emptyBoard 0, chi1 ((a₁ - 1 : ℕ) : ZMod 10),
        chi1 (0 : ZMod 10), inR0_emptyBoard rfl, inR0_emptyBoard rfl, ?_,
        by simp; omega, by simp; omega, ?_⟩
      · simpa [hs1, chi1_neg_one_eq_zero] using hR
      · rw [hv]
        simpa using (equiv_emptyBoard_XX h1).trans (equiv_add_emptyBoard_zero _)
    · have hs2' : ((a₂ - 2 : ℕ) : ZMod 10) = (a₂ : ZMod 10) - 2 := by
        rw [Nat.cast_sub ha2, Nat.cast_ofNat]
      refine ⟨emptyBoard (a₁ - 1), emptyBoard (a₂ - 2), chi1 ((a₁ - 1 : ℕ) : ZMod 10),
        chi1 ((a₂ - 2 : ℕ) : ZMod 10), inR0_emptyBoard rfl, inR0_emptyBoard rfl, ?_,
        by simp; omega, by simp; omega, ?_⟩
      · simpa [hs1, hs2'] using hR
      · rw [hv]
        simpa [show (a₂ - 1) - 1 = a₂ - 2 by omega] using
          equiv_append_XX_append h1 (by omega : 1 ≤ a₂ - 1)

/-- Left boundary-move reply on an empty board `[a]` in $R_s^{(0)}$ with `2 ≤ a`: from
`[X (a - 1)]`, playing at distance `1` or `2` reaches a game equivalent to a strictly smaller
regular board in $R_s$. -/
theorem lem_R0_border {s : ℤ} {a : ℕ} (ha : InR0 s (emptyBoard a)) (h2 : 2 ≤ a) :
    ∃ v : Board, Step (singleX 0 (a - 1)) v ∧
      ∃ r : Board, InRegular s r ∧ emptyCount r < a ∧
        (treblecrossGame v).Equiv (treblecrossGame r) := by
  have hs : chi1 (a : ZMod 10) = s := inR0_emptyBoard_val ha
  rcases eq_or_lt_of_le h2 with rfl | h3
  · have hs1 : s = 1 := by rw [← hs]; decide
    refine ⟨betweenX 0 0 0, step_singleX_right (a := 0) (b₁ := 0) (b₂ := 0) (b := 1) rfl,
      emptyBoard 0, inRegular_of_inR0 (inR0_emptyBoard (by rw [hs1]; decide)), by simp, ?_⟩
    simpa [betweenX] using equiv_XX_zero.trans equiv_emptyBoard_zero.symm
  · have hsub : ((a - 3 : ℕ) : ZMod 10) = (a : ZMod 10) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ a), Nat.cast_ofNat]
    rcases chi1_sub_three_cases (a : ZMod 10) with hL | hR
    · rw [← hsub, hs] at hL
      refine ⟨betweenX 0 0 (a - 2), step_singleX_right (by omega), emptyBoard (a - 3),
        inRegular_of_inR0 (inR0_emptyBoard hL), by simp; omega, ?_⟩
      have hv : betweenX 0 0 (a - 2) = [true, true] ++ emptyBoard (a - 2) := by
        simp [betweenX]
      rw [hv]
      simpa [show (a - 2) - 1 = a - 3 by omega] using equiv_XX_emptyBoard (by omega : 1 ≤ a - 2)
    · rw [← hsub, hs] at hR
      refine ⟨betweenX 0 1 (a - 3), step_singleX_right (by omega), singleX 0 (a - 3),
        inRegular_of_inR1 (inR1_singleX (by simpa using hR)), by simp; omega, ?_⟩
      have hv : betweenX 0 1 (a - 3) = [true, false, true] ++ emptyBoard (a - 3) := by
        simp [betweenX, emptyBoard_one]
      rw [hv]
      exact equiv_X1X_emptyBoard (a - 3)

/-- Right boundary-move reply on an empty board `[a]` in $R_s^{(0)}$ with `2 ≤ a`: symmetric
counterpart of `lem_R0_border` for `[(a - 1) X]`. -/
theorem lem_R0_border_right {s : ℤ} {a : ℕ} (ha : InR0 s (emptyBoard a)) (h2 : 2 ≤ a) :
    ∃ v : Board, Step (singleX (a - 1) 0) v ∧
      ∃ r : Board, InRegular s r ∧ emptyCount r < a ∧
        (treblecrossGame v).Equiv (treblecrossGame r) := by
  obtain ⟨v, hv, r, hr, hcnt, heq⟩ := lem_R0_border ha h2
  refine ⟨v.reverse, ?_, r.reverse, inRegular_reverse hr, ?_,
    (equiv_reverse v).trans (heq.trans (equiv_reverse r).symm)⟩
  · simpa [singleX_reverse] using step_reverse hv
  · simpa [emptyCount_reverse] using hcnt

/-- Outbound move from any non-empty board `[a]` in $R_s^{(0)}$ into $R_{-s}^{(1)} \cup
R_{-s}^*$. -/
theorem lem_R0_reduce {s : ℤ} {a : ℕ} (ha : InR0 s (emptyBoard a)) (h1 : 1 ≤ a) :
    ∃ v : Board, Step (emptyBoard a) v ∧ (InR1 (-s) v ∨ InRStar (-s) v) := by
  have hs : chi1 (a : ZMod 10) = s := inR0_emptyBoard_val ha
  have hlt : a % 10 < 10 := Nat.mod_lt a (by omega)
  interval_cases hmod : a % 10
  · refine ⟨singleX 2 (a - 3), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 3), show (a - 3) % 10 = 7 by omega]
    decide
  · refine ⟨singleX 0 (a - 1), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 1), show (a - 1) % 10 = 0 by omega]
    decide
  · have hs1 : -s = -1 := by rw [← hs, chi1_natCast_mod a, hmod]; decide
    exact ⟨singleX 0 (a - 1), step_emptyBoard (by omega),
      Or.inr (inRStar_singleX_zero (Or.inr ⟨hs1, by omega⟩))⟩
  · refine ⟨singleX 0 (a - 1), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 1), show (a - 1) % 10 = 2 by omega]
    decide
  · refine ⟨singleX 0 (a - 1), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 1), show (a - 1) % 10 = 3 by omega]
    decide
  · refine ⟨singleX 2 (a - 3), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 3), show (a - 3) % 10 = 2 by omega]
    decide
  · refine ⟨singleX 0 (a - 1), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 1), show (a - 1) % 10 = 5 by omega]
    decide
  · have hs1 : -s = 1 := by rw [← hs, chi1_natCast_mod a, hmod]; decide
    exact ⟨singleX 0 (a - 1), step_emptyBoard (by omega),
      Or.inr (inRStar_singleX_zero (Or.inl ⟨hs1, by omega⟩))⟩
  · refine ⟨singleX 2 (a - 3), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 3), show (a - 3) % 10 = 5 by omega]
    decide
  · refine ⟨singleX 0 (a - 1), step_emptyBoard (by omega), Or.inl (inR1_singleX ?_)⟩
    rw [← hs, chi1_natCast_mod a, hmod, chi2_natCast_mod (a - 1), show (a - 1) % 10 = 8 by omega]
    decide

/-! ### 3. General Single-Piece States $R_s^{(1)}$ -/

/-- Adjacent move on the right segment of `[a X b]` in $R_s^{(1)}$ (`b_1 = 0`, `lem:R1_reduce`,
`mainthm.tex`): the resulting position `[a X 0 X b_2]` decomposes into a sum of smaller regular
positions with flipped parity product `s_1 * s_2 = -s`. -/
theorem lem_R1_reduce {s : ℤ} {a b b₁ b₂ : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b))
    (hsum : b₁ + b₂ + 1 = b) (hb1 : b₁ = 0) :
    ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = -s ∧
      emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
      (treblecrossGame (betweenX a b₁ b₂)).Equiv
        (treblecrossGame v₁ + treblecrossGame v₂) := by
  subst hb1
  obtain ⟨hprod, hchia, hchib⟩ := inR1_singleX_params hs hr
  have hs1a := chi2_eq_pm_one_of_ne_zero hchia
  have hs1b := chi2_eq_pm_one_of_ne_zero hchib
  have hb2 : 2 ≤ b := by
    rcases chi2_ne_zero_mod hchib with h | h | h | h | h | h <;> omega
  have hns2 : -chi2 (b : ZMod 10) = 1 ∨ -chi2 (b : ZMod 10) = -1 := by
    rcases hs1b with h | h <;> simp [h]
  have hmul : chi2 (a : ZMod 10) * (-chi2 (b : ZMod 10)) = -s := by
    rw [mul_neg, hprod]
  have hb2eq : b₂ = b - 1 := by omega
  subst hb2eq
  have hchi2b : chi1 ((b - 2 : ℕ) : ZMod 10) = -chi2 (b : ZMod 10) := by
    rw [Nat.cast_sub hb2, Nat.cast_ofNat]
    exact ((proposition_2_1 (b : ZMod 10) 0).2.2.2.2.2.2.1 hchib).2.1
  have hbw : betweenX a 0 (b - 1) = emptyBoard a ++ [true, true] ++ emptyBoard (b - 1) := by
    simp [betweenX, List.append_assoc]
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · refine ⟨emptyBoard 0, emptyBoard (b - 2), 1, -chi2 (b : ZMod 10), Or.inl rfl, hns2,
      inRegular_of_inR0 (inR0_emptyBoard (by decide)),
      inRegular_of_inR0 (inR0_emptyBoard hchi2b), ?_, by simp; omega, by simp; omega, ?_⟩
    · have h0 : chi2 (0 : ZMod 10) = 1 := by decide
      simpa [h0] using hmul
    · rw [hbw]
      simpa [show (b - 1) - 1 = b - 2 by omega] using
        (equiv_XX_emptyBoard (by omega : 1 ≤ b - 1)).trans (equiv_emptyBoard_zero_add _)
  · have hchi1a : chi1 ((a - 1 : ℕ) : ZMod 10) = chi2 (a : ZMod 10) := by
      rw [Nat.cast_sub ha1, Nat.cast_one]
      exact ((proposition_2_1 (a : ZMod 10) 0).2.2.2.2.2.2.1 hchia).1
    refine ⟨emptyBoard (a - 1), emptyBoard (b - 2), chi2 (a : ZMod 10), -chi2 (b : ZMod 10),
      hs1a, hns2, inRegular_of_inR0 (inR0_emptyBoard hchi1a),
      inRegular_of_inR0 (inR0_emptyBoard hchi2b), hmul, by simp; omega, by simp; omega, ?_⟩
    rw [hbw]
    simpa [show (b - 1) - 1 = b - 2 by omega] using
      equiv_append_XX_append ha1 (by omega : 1 ≤ b - 1)

/-- Adjacent move on the left segment of `[a X b]` in $R_s^{(1)}$ (`a_2 = 0`): symmetric
counterpart of `lem_R1_reduce`. -/
theorem lem_R1_reduce_left {s : ℤ} {a a₁ a₂ b : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b))
    (hsum : a₁ + a₂ + 1 = a) (ha2 : a₂ = 0) :
    ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = -s ∧
      emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
      (treblecrossGame (betweenX a₁ a₂ b)).Equiv
        (treblecrossGame v₁ + treblecrossGame v₂) := by
  have hr' : InR1 s (singleX b a) := by simpa [singleX_reverse] using inR1_reverse hr
  obtain ⟨v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
    lem_R1_reduce hs hr' (by omega : a₂ + a₁ + 1 = a) ha2
  refine ⟨v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, by omega, by omega, ?_⟩
  have hrev := (equiv_reverse (betweenX a₁ a₂ b)).symm
  rw [betweenX_reverse] at hrev
  exact hrev.trans heq

/-- Distance-2 move on the right segment of `[a X b]` in $R_s^{(1)}$ (`b_1 = 1`, `lem:R1_dist2`,
`mainthm.tex`): from `[a X 1 X b_2]`, either `b = 2` and the position reduces directly to
`[a X] ∈ R_{-s}^{(1)}`, or `3 ≤ b` and playing adjacent right of the second `X` decomposes into
`[a X] + [(b - 4)]` (with `[0]` when `b = 3`) of parity product `s`. -/
theorem lem_R1_dist2 {s : ℤ} {a b b₂ : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b))
    (hsum : 1 + b₂ + 1 = b) :
    (b = 2 ∧ ∃ r : Board, InR1 (-s) r ∧ emptyCount r < a + b ∧
      (treblecrossGame (betweenX a 1 0)).Equiv (treblecrossGame r)) ∨
    (3 ≤ b ∧ ∃ v : Board, Step (betweenX a 1 b₂) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂)) := by
  obtain ⟨hprod, hchia, hchib⟩ := inR1_singleX_params hs hr
  have hs1a := chi2_eq_pm_one_of_ne_zero hchia
  rcases eq_or_lt_of_le (by omega : 2 ≤ b) with rfl | hb3
  · refine Or.inl ⟨rfl, singleX a 0, inR1_singleX ?_, by simp, ?_⟩
    · rw [← hprod, show chi2 ((0 : ℕ) : ZMod 10) = 1 by decide,
        show chi2 ((2 : ℕ) : ZMod 10) = -1 by decide]
      ring
    · have hbw : betweenX a 1 0 = emptyBoard a ++ [true, false, true] := by
        simp [betweenX, emptyBoard_one]
      rw [hbw]
      exact equiv_emptyBoard_X1X a
  · have hb3' : 3 ≤ b := hb3
    have hb2eq : b₂ = b - 2 := by omega
    subst hb2eq
    have hvlist : emptyBoard a ++ [true] ++ emptyBoard 1 ++ [true] ++ emptyBoard 0 ++ [true] ++
        emptyBoard (b - 3) =
        emptyBoard a ++ [true, false, true] ++ ([true] ++ emptyBoard (b - 3)) := by
      simp [emptyBoard_one, List.append_assoc]
    have hv_valid : IsValidBoard
        (emptyBoard a ++ [true, false, true] ++ ([true] ++ emptyBoard (b - 3))) :=
      isValidBoard_singleX_append_X1X_XX a (b - 3)
    have hstep : Step (betweenX a 1 (b - 2))
        (emptyBoard a ++ [true] ++ emptyBoard 1 ++ [true] ++ emptyBoard 0 ++ [true] ++
          emptyBoard (b - 3)) :=
      step_betweenX_right (by omega : 0 + (b - 3) + 1 = b - 2) (by rw [hvlist]; exact hv_valid)
    have hsplit : (treblecrossGame (emptyBoard a ++ [true] ++ emptyBoard 1 ++ [true] ++
          emptyBoard 0 ++ [true] ++ emptyBoard (b - 3))).Equiv
        (treblecrossGame (singleX a 0) +
          treblecrossGame ([true, true] ++ emptyBoard (b - 3))) := by
      rw [hvlist, singleX_zero_right]
      simpa [List.append_assoc] using (relabelling_append_X1X_append hv_valid).equiv
    have hv1 : InRegular (chi2 (a : ZMod 10)) (singleX a 0) :=
      inRegular_of_inR1 (inR1_singleX (by simp [show chi2 (0 : ZMod 10) = 1 by decide]))
    rcases eq_or_lt_of_le hb3' with rfl | hb4
    · refine Or.inr ⟨le_rfl, _, hstep, singleX a 0, emptyBoard 0, chi2 (a : ZMod 10), 1,
        hs1a, Or.inl rfl, hv1, inRegular_of_inR0 (inR0_emptyBoard (by decide)), ?_,
        by simp, by simp, ?_⟩
      · rw [← hprod, show chi2 ((3 : ℕ) : ZMod 10) = 1 by decide, mul_one]
      · refine hsplit.trans ((PGame.Equiv.refl _).add_congr ?_)
        simpa using equiv_XX_zero.trans equiv_emptyBoard_zero.symm
    · have hb4' : 4 ≤ b := hb4
      have hcb4 : ((b - 4 : ℕ) : ZMod 10) = (b : ZMod 10) - 4 := by
        rw [Nat.cast_sub hb4', Nat.cast_ofNat]
      have hchi4 : chi1 ((b - 4 : ℕ) : ZMod 10) = chi2 (b : ZMod 10) := by
        rw [hcb4]
        exact ((proposition_2_1 (b : ZMod 10) 0).2.2.2.2.2.2.1 hchib).2.2
      refine Or.inr ⟨hb3', _, hstep, singleX a 0, emptyBoard (b - 4),
        chi2 (a : ZMod 10), chi1 ((b - 4 : ℕ) : ZMod 10),
        hs1a, chi1_eq_one_or_neg_one _, hv1, inRegular_of_inR0 (inR0_emptyBoard rfl),
        by rw [hchi4, hprod], by simp; omega, by simp; omega, ?_⟩
      refine hsplit.trans ((PGame.Equiv.refl _).add_congr ?_)
      simpa [show (b - 3) - 1 = b - 4 by omega] using
        equiv_XX_emptyBoard (by omega : 1 ≤ b - 3)

/-- Distance-2 move on the left segment of `[a X b]` in $R_s^{(1)}$ (`a_2 = 1`): symmetric
counterpart of `lem_R1_dist2`. -/
theorem lem_R1_dist2_left {s : ℤ} {a a₁ b : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b))
    (hsum : a₁ + 1 + 1 = a) :
    (a = 2 ∧ ∃ r : Board, InR1 (-s) r ∧ emptyCount r < a + b ∧
      (treblecrossGame (betweenX 0 1 b)).Equiv (treblecrossGame r)) ∨
    (3 ≤ a ∧ ∃ v : Board, Step (betweenX a₁ 1 b) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂)) := by
  have hr' : InR1 s (singleX b a) := by simpa [singleX_reverse] using inR1_reverse hr
  rcases lem_R1_dist2 hs hr' (by omega : 1 + a₁ + 1 = a) with
    ⟨ha2, r, hr1, hcnt, heq⟩ |
    ⟨ha3, v, hv, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩
  · refine Or.inl ⟨ha2, r, hr1, by omega, ?_⟩
    have hrev := (equiv_reverse (betweenX 0 1 b)).symm
    rw [betweenX_reverse] at hrev
    exact hrev.trans heq
  · refine Or.inr ⟨ha3, v.reverse, ?_, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod,
      by omega, by omega, (equiv_reverse v).trans heq⟩
    simpa [betweenX_reverse] using step_reverse hv

/-- Interior-move reply on the right segment of `[a X b]` in $R_s^{(1)}$ (`2 ≤ b_1`, `1 ≤ b_2`):
playing adjacent to the second `X` decomposes into smaller regular positions with product `s`. -/
theorem lem_R1_normal {s : ℤ} {a b b₁ b₂ : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b))
    (hsum : b₁ + b₂ + 1 = b) (h1 : 2 ≤ b₁) (h2 : 1 ≤ b₂) :
    ∃ v : Board, Step (betweenX a b₁ b₂) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  obtain ⟨hprod, hchia, hchib⟩ := inR1_singleX_params hs hr
  have hs1a := chi2_eq_pm_one_of_ne_zero hchia
  have hcast : ((b₁ : ZMod 10) + (b₂ : ZMod 10) + 1) = (b : ZMod 10) := by
    rw [← hsum]; push_cast; ring
  have hchib' : chi2 ((b₁ : ZMod 10) + (b₂ : ZMod 10) + 1) ≠ 0 := by rwa [hcast]
  rcases chi2_normal_cases (b₁ : ZMod 10) (b₂ : ZMod 10) hchib' with ⟨hL, hneL⟩ | ⟨hR, hneR⟩
  · rw [hcast] at hL
    have hs1b := chi2_eq_pm_one_of_ne_zero hneL
    have hmul1 : chi2 (a : ZMod 10) * chi2 ((b₁ : ZMod 10) - 2) = 1 ∨
        chi2 (a : ZMod 10) * chi2 ((b₁ : ZMod 10) - 2) = -1 := by
      rcases hs1a with ha' | ha' <;> rcases hs1b with hb' | hb' <;> simp [ha', hb']
    have hcb1 : ((b₁ - 2 : ℕ) : ZMod 10) = (b₁ : ZMod 10) - 2 := by
      rw [Nat.cast_sub h1, Nat.cast_ofNat]
    have hcb2 : ((b₂ - 1 : ℕ) : ZMod 10) = (b₂ : ZMod 10) - 1 := by
      rw [Nat.cast_sub h2, Nat.cast_one]
    refine ⟨emptyBoard a ++ [true] ++ emptyBoard (b₁ - 1) ++ [true] ++ emptyBoard 0 ++
        [true] ++ emptyBoard b₂,
      step_betweenX_middle (by omega : (b₁ - 1) + 0 + 1 = b₁)
        (isValidBoard_mid_XX_singleX (by omega : 1 ≤ b₁ - 1) h2),
      singleX a (b₁ - 2), emptyBoard (b₂ - 1),
      chi2 (a : ZMod 10) * chi2 ((b₁ - 2 : ℕ) : ZMod 10), chi1 ((b₂ - 1 : ℕ) : ZMod 10),
      by simpa [hcb1] using hmul1, chi1_eq_one_or_neg_one _,
      inRegular_of_inR1 (inR1_singleX rfl), inRegular_of_inR0 (inR0_emptyBoard rfl), ?_,
      by simp; omega, by simp; omega, ?_⟩
    · rw [mul_assoc, hcb1, hcb2, hL, hprod]
    · simpa [show (b₁ - 1) - 1 = b₁ - 2 by omega, List.append_assoc] using
        equiv_mid_XX_singleX (a := a) (by omega : 1 ≤ b₁ - 1) h2
  · rw [hcast] at hR
    have hs1b := chi2_eq_pm_one_of_ne_zero hneR
    have hmul1 : chi2 (a : ZMod 10) * chi2 ((b₁ : ZMod 10) - 1) = 1 ∨
        chi2 (a : ZMod 10) * chi2 ((b₁ : ZMod 10) - 1) = -1 := by
      rcases hs1a with ha' | ha' <;> rcases hs1b with hb' | hb' <;> simp [ha', hb']
    have hcb1 : ((b₁ - 1 : ℕ) : ZMod 10) = (b₁ : ZMod 10) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b₁), Nat.cast_one]
    rcases Nat.lt_or_ge b₂ 2 with hb2 | hb2
    · have hb2' : b₂ = 1 := by omega
      subst hb2'
      refine ⟨emptyBoard a ++ [true] ++ emptyBoard b₁ ++ [true] ++ emptyBoard 0 ++ [true] ++
          emptyBoard 0,
        step_betweenX_right (by omega : 0 + 0 + 1 = 1)
          (isValidBoard_mid_XX_zero (by omega : 1 ≤ b₁)),
        singleX a (b₁ - 1), emptyBoard 0,
        chi2 (a : ZMod 10) * chi2 ((b₁ - 1 : ℕ) : ZMod 10), chi1 (0 : ZMod 10),
        by simpa [hcb1] using hmul1, chi1_eq_one_or_neg_one _,
        inRegular_of_inR1 (inR1_singleX rfl), inRegular_of_inR0 (inR0_emptyBoard rfl), ?_,
        by simp; omega, by simp; omega, ?_⟩
      · have hzero : chi1 (0 : ZMod 10) = chi1 (((1 : ℕ) : ZMod 10) - 2) :=
          chi1_neg_one_eq_zero.symm
        rw [mul_assoc, hcb1, hzero, hR, hprod]
      · simpa [List.append_assoc] using
          (equiv_X_emptyBoard_XX (a := a) (by omega : 1 ≤ b₁)).trans
            (equiv_add_emptyBoard_zero _)
    · have hcb2 : ((b₂ - 2 : ℕ) : ZMod 10) = (b₂ : ZMod 10) - 2 := by
        rw [Nat.cast_sub hb2, Nat.cast_ofNat]
      refine ⟨emptyBoard a ++ [true] ++ emptyBoard b₁ ++ [true] ++ emptyBoard 0 ++ [true] ++
          emptyBoard (b₂ - 1),
        step_betweenX_right (by omega : 0 + (b₂ - 1) + 1 = b₂)
          (isValidBoard_mid_XX_singleX (by omega : 1 ≤ b₁) (by omega : 1 ≤ b₂ - 1)),
        singleX a (b₁ - 1), emptyBoard (b₂ - 2),
        chi2 (a : ZMod 10) * chi2 ((b₁ - 1 : ℕ) : ZMod 10), chi1 ((b₂ - 2 : ℕ) : ZMod 10),
        by simpa [hcb1] using hmul1, chi1_eq_one_or_neg_one _,
        inRegular_of_inR1 (inR1_singleX rfl), inRegular_of_inR0 (inR0_emptyBoard rfl), ?_,
        by simp; omega, by simp; omega, ?_⟩
      · rw [mul_assoc, hcb1, hcb2, hR, hprod]
      · simpa [show (b₂ - 1) - 1 = b₂ - 2 by omega, List.append_assoc] using
          equiv_mid_XX_singleX (a := a) (by omega : 1 ≤ b₁) (by omega : 1 ≤ b₂ - 1)

/-- Interior-move reply on the left segment of `[a X b]` in $R_s^{(1)}$ (`1 ≤ a_1`, `2 ≤ a_2`):
symmetric counterpart of `lem_R1_normal`. -/
theorem lem_R1_normal_left {s : ℤ} {a a₁ a₂ b : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b))
    (hsum : a₁ + a₂ + 1 = a) (h1 : 1 ≤ a₁) (h2 : 2 ≤ a₂) :
    ∃ v : Board, Step (betweenX a₁ a₂ b) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  have hr' : InR1 s (singleX b a) := by simpa [singleX_reverse] using inR1_reverse hr
  obtain ⟨v, hv, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
    lem_R1_normal hs hr' (by omega : a₂ + a₁ + 1 = a) h2 h1
  refine ⟨v.reverse, ?_, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, by omega, by omega,
    (equiv_reverse v).trans heq⟩
  simpa [betweenX_reverse] using step_reverse hv

/-- Right boundary-move reply on `[a X b]` in $R_s^{(1)}$ (`3 ≤ b`): from `[a X (b - 1) X]`,
playing either next to the left `X` (when `2 ≤ a`) or inside the middle gap (when `a = 0`)
decomposes into smaller regular positions with product `s`. -/
theorem lem_R1_border {s : ℤ} {a b : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b)) (hb : 3 ≤ b) :
    ∃ v : Board, Step (betweenX a (b - 1) 0) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  obtain ⟨hprod, hchia, hchib⟩ := inR1_singleX_params hs hr
  have hs1a := chi2_eq_pm_one_of_ne_zero hchia
  have hs1b := chi2_eq_pm_one_of_ne_zero hchib
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · have ha0 : a = 0 := by
      rcases chi2_ne_zero_mod hchia with h | h | h | h | h | h <;> omega
    subst ha0
    have hs_eq : chi2 (b : ZMod 10) = s := by
      simpa [show chi2 (0 : ZMod 10) = 1 by decide] using hprod
    rcases chi2_ne_zero_mod hchib with hmod | hmod | hmod | hmod | hmod | hmod
    · refine ⟨[true, true] ++ emptyBoard (b - 2) ++ [true],
        (step_betweenX_ends_iff (b - 1) _).mpr ⟨0, b - 2, by omega, Or.inr (by omega), rfl⟩,
        emptyBoard 0, singleX (b - 3) 0, 1, s, Or.inl rfl, hs,
        inRegular_of_inR0 (inR0_emptyBoard (by decide)),
        inRegular_of_inR1 (inR1_singleX ?_), by simp, by simp; omega, by simp; omega, ?_⟩
      · rw [← hs_eq, chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 3),
          show (b - 3) % 10 = 7 by omega]
        decide
      · simpa [show (b - 2) - 1 = b - 3 by omega, List.append_assoc] using
          (equiv_XX_emptyBoard_X (b := 0) (by omega : 1 ≤ b - 2)).trans
            (equiv_emptyBoard_zero_add _)
    · have hs' : s = -1 := by rw [← hs_eq, chi2_natCast_mod b, hmod]; decide
      exact ⟨[true, false, true] ++ emptyBoard (b - 3) ++ [true],
        (step_betweenX_ends_iff (b - 1) _).mpr ⟨1, b - 3, by omega, Or.inl (by omega), rfl⟩,
        emptyBoard 0, betweenX 0 (b - 3) 0, 1, s, Or.inl rfl, hs,
        inRegular_of_inR0 (inR0_emptyBoard (by decide)),
        inRegular_of_inRStar (inRStar_betweenX_zero (Or.inr ⟨hs', by omega⟩)),
        by simp, by simp; omega, by simp; omega,
        (equiv_X1X_emptyBoard_X (b - 3)).trans (equiv_emptyBoard_zero_add _)⟩
    · refine ⟨[true, true] ++ emptyBoard (b - 2) ++ [true],
        (step_betweenX_ends_iff (b - 1) _).mpr ⟨0, b - 2, by omega, Or.inr (by omega), rfl⟩,
        emptyBoard 0, singleX (b - 3) 0, 1, s, Or.inl rfl, hs,
        inRegular_of_inR0 (inR0_emptyBoard (by decide)),
        inRegular_of_inR1 (inR1_singleX ?_), by simp, by simp; omega, by simp; omega, ?_⟩
      · rw [← hs_eq, chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 3),
          show (b - 3) % 10 = 0 by omega]
        decide
      · simpa [show (b - 2) - 1 = b - 3 by omega, List.append_assoc] using
          (equiv_XX_emptyBoard_X (b := 0) (by omega : 1 ≤ b - 2)).trans
            (equiv_emptyBoard_zero_add _)
    · refine ⟨[true, true] ++ emptyBoard (b - 2) ++ [true],
        (step_betweenX_ends_iff (b - 1) _).mpr ⟨0, b - 2, by omega, Or.inr (by omega), rfl⟩,
        emptyBoard 0, singleX (b - 3) 0, 1, s, Or.inl rfl, hs,
        inRegular_of_inR0 (inR0_emptyBoard (by decide)),
        inRegular_of_inR1 (inR1_singleX ?_), by simp, by simp; omega, by simp; omega, ?_⟩
      · rw [← hs_eq, chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 3),
          show (b - 3) % 10 = 2 by omega]
        decide
      · simpa [show (b - 2) - 1 = b - 3 by omega, List.append_assoc] using
          (equiv_XX_emptyBoard_X (b := 0) (by omega : 1 ≤ b - 2)).trans
            (equiv_emptyBoard_zero_add _)
    · have hs' : s = 1 := by rw [← hs_eq, chi2_natCast_mod b, hmod]; decide
      exact ⟨[true, false, true] ++ emptyBoard (b - 3) ++ [true],
        (step_betweenX_ends_iff (b - 1) _).mpr ⟨1, b - 3, by omega, Or.inl (by omega), rfl⟩,
        emptyBoard 0, betweenX 0 (b - 3) 0, 1, s, Or.inl rfl, hs,
        inRegular_of_inR0 (inR0_emptyBoard (by decide)),
        inRegular_of_inRStar (inRStar_betweenX_zero (Or.inl ⟨hs', by omega⟩)),
        by simp, by simp; omega, by simp; omega,
        (equiv_X1X_emptyBoard_X (b - 3)).trans (equiv_emptyBoard_zero_add _)⟩
    · refine ⟨[true, true] ++ emptyBoard (b - 2) ++ [true],
        (step_betweenX_ends_iff (b - 1) _).mpr ⟨0, b - 2, by omega, Or.inr (by omega), rfl⟩,
        emptyBoard 0, singleX (b - 3) 0, 1, s, Or.inl rfl, hs,
        inRegular_of_inR0 (inR0_emptyBoard (by decide)),
        inRegular_of_inR1 (inR1_singleX ?_), by simp, by simp; omega, by simp; omega, ?_⟩
      · rw [← hs_eq, chi2_natCast_mod b, hmod, chi2_natCast_mod (b - 3),
          show (b - 3) % 10 = 5 by omega]
        decide
      · simpa [show (b - 2) - 1 = b - 3 by omega, List.append_assoc] using
          (equiv_XX_emptyBoard_X (b := 0) (by omega : 1 ≤ b - 2)).trans
            (equiv_emptyBoard_zero_add _)
  · have hchia2 : chi1 ((a - 2 : ℕ) : ZMod 10) = -chi2 (a : ZMod 10) := by
      rw [Nat.cast_sub ha2, Nat.cast_ofNat]
      exact ((proposition_2_1 (a : ZMod 10) 0).2.2.2.2.2.2.1 hchia).2.1
    have hns1 : -chi2 (a : ZMod 10) = 1 ∨ -chi2 (a : ZMod 10) = -1 := by
      rcases hs1a with h | h <;> simp [h]
    have hns2 : -chi2 (b : ZMod 10) = 1 ∨ -chi2 (b : ZMod 10) = -1 := by
      rcases hs1b with h | h <;> simp [h]
    have hv2 : InRegular (-chi2 (b : ZMod 10)) (singleX (b - 2) 0) := by
      simpa [singleX_reverse] using inRegular_reverse
        (inRegular_singleX_zero_sub_two (by omega : 2 ≤ b) hchib)
    refine ⟨emptyBoard (a - 1) ++ [true] ++ emptyBoard 0 ++ [true] ++ emptyBoard (b - 1) ++
        [true] ++ emptyBoard 0,
      step_betweenX_left (by omega : (a - 1) + 0 + 1 = a)
        (isValidBoard_singleX_XX_mid (by omega : 1 ≤ a - 1) (by omega : 1 ≤ b - 1)),
      emptyBoard (a - 2), singleX (b - 2) 0, -chi2 (a : ZMod 10), -chi2 (b : ZMod 10),
      hns1, hns2, inRegular_of_inR0 (inR0_emptyBoard hchia2), hv2,
      by rw [neg_mul_neg, hprod], by simp; omega, by simp; omega, ?_⟩
    simpa [show (a - 1) - 1 = a - 2 by omega, show (b - 1) - 1 = b - 2 by omega,
        List.append_assoc] using
      equiv_singleX_XX_mid (b := 0) (by omega : 1 ≤ a - 1) (by omega : 1 ≤ b - 1)

/-- Left boundary-move reply on `[a X b]` in $R_s^{(1)}$ (`3 ≤ a`): symmetric counterpart of
`lem_R1_border` for `[X (a - 1) X b]`. -/
theorem lem_R1_border_left {s : ℤ} {a b : ℕ}
    (hs : s = 1 ∨ s = -1) (hr : InR1 s (singleX a b)) (ha : 3 ≤ a) :
    ∃ v : Board, Step (betweenX 0 (a - 1) b) v ∧
      ∃ v₁ v₂ : Board, ∃ s₁ s₂ : ℤ,
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        InRegular s₁ v₁ ∧ InRegular s₂ v₂ ∧ s₁ * s₂ = s ∧
        emptyCount v₁ < a + b ∧ emptyCount v₂ < a + b ∧
        (treblecrossGame v).Equiv (treblecrossGame v₁ + treblecrossGame v₂) := by
  have hr' : InR1 s (singleX b a) := by simpa [singleX_reverse] using inR1_reverse hr
  obtain ⟨v, hv, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, hc1, hc2, heq⟩ :=
    lem_R1_border hs hr' ha
  refine ⟨v.reverse, ?_, v₁, v₂, s₁, s₂, hs1, hs2, hv1, hv2, hprod, by omega, by omega,
    (equiv_reverse v).trans heq⟩
  simpa [betweenX_reverse] using step_reverse hv

end Papers.arxiv_2604_16759
