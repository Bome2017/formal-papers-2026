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

public import «Papers».arxiv_2604_16759.MainTheorem
public import «Papers».arxiv_2604_16759.CircularBoards

import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Open Problems, Generalized Odd $k$-Cross Base Case, and Circular Chessboards

This module formalizes the conjectures, base-case parity theorem, and circular-board theorem from
Section 5 of *A Weak Solution of Inverse Treblecross* (`arXiv:2604.16759v2`):

1. **Completeness of regular positions (`conj:cover`)**: exact equivalence `ConjCover` and
   `conjCover_iff`, the `a, b ≥ 2` restriction `ConjCoverGeTwo` (`conjCover_implies_geTwo`), the
   boundary-membership clarification `inRegular_singleX_1_0` (`[1 X 0] ∈ R_{-1}^* \ R_{-1}^{(1)}`),
   verification `not_isRegular_cover_exceptions` and `cover_exceptions_backward` for the four
   isolated single-piece exceptions `[1 X 1]`, `[1 X 4]`, `[4 X 1]`, and `[4 X 4]`, exact
   Sprague–Grundy evaluations `sgValue_singleX_1_1`, `sgValue_singleX_1_4`, `sgValue_singleX_4_1`,
   `sgValue_singleX_4_4`, and equivalence `conjCover_iff_inclusion`.
2. **Asymptotic periodicity of single-piece positions (`conj:preperiod`)**: preperiod bound
   `conjPreperiodBound`, statement `ConjPreperiod`, and periodicity consequence
   `conjPreperiod_period_ten`.
3. **Generalized odd $k$-cross (`conj:k_odd`)**: statement `ConjKOdd`, verification `conjKOdd_one`
   for $m = 1$ ($k = 3$) via `thm_main_SG_chi1`, and the parity base case
   `kCrossSgValue_emptyBoard_lt` ($\mathcal{G}_k([a]) = a \bmod 2$ for $a < k$).
4. **Circular chessboards (`prop:circle`)**: full proof of `circular_chessboards_proposition`
   evaluating $\mathcal{G}((l)) = 0$ for $l \bmod 10 \in \{0, 2, 3, 4, 6, 7, 8\}$ and
   $\mathcal{G}((l)) = 1$ for $l \bmod 10 = 5$.

## Main declarations

- `Papers.«arxiv-2604.16759».ConjCover`, `Papers.«arxiv-2604.16759».conjCover_iff`,
  `Papers.«arxiv-2604.16759».ConjCoverGeTwo`, `Papers.«arxiv-2604.16759».conjCoverGeTwo_iff`,
  `Papers.«arxiv-2604.16759».conjCover_implies_geTwo`,
  `Papers.«arxiv-2604.16759».inRegular_singleX_1_0`,
  `Papers.«arxiv-2604.16759».not_isRegular_cover_exceptions`,
  `Papers.«arxiv-2604.16759».sgValue_singleX_1_1`,
  `Papers.«arxiv-2604.16759».sgValue_singleX_1_4`,
  `Papers.«arxiv-2604.16759».sgValue_singleX_4_1`,
  `Papers.«arxiv-2604.16759».sgValue_singleX_4_4`,
  `Papers.«arxiv-2604.16759».cover_exceptions_backward`,
  `Papers.«arxiv-2604.16759».conjCover_iff_inclusion`: cover conjecture and exception analysis.
- `Papers.«arxiv-2604.16759».conjPreperiodBound`,
  `Papers.«arxiv-2604.16759».conjPreperiodBound_one`,
  `Papers.«arxiv-2604.16759».conjPreperiodBound_four`,
  `Papers.«arxiv-2604.16759».ConjPreperiod`, `Papers.«arxiv-2604.16759».conjPreperiod_iff`,
  `Papers.«arxiv-2604.16759».conjPreperiod_period_ten`: single-piece asymptotic periodicity
  conjecture and period-$10$ consequence.
- `Papers.«arxiv-2604.16759».ConjKOdd`, `Papers.«arxiv-2604.16759».conjKOdd_iff`,
  `Papers.«arxiv-2604.16759».conjKOdd_one`,
  `Papers.«arxiv-2604.16759».kCrossSgValue_emptyBoard_lt`: odd $k$-cross conjecture, base
  verification at $m = 1$, and small-board parity theorem.
- `Papers.«arxiv-2604.16759».circular_chessboards_proposition`: Proposition `prop:circle` on
  empty circular boards.

## Source correspondence

- `openprob_new.tex` (Section 5.1, lines 14–27): Conjecture `conj:cover` and Remark (`ConjCover`,
  `ConjCoverGeTwo`, `conjCover_implies_geTwo`, `inRegular_singleX_1_0`,
  `not_isRegular_cover_exceptions`, `sgValue_singleX_1_1`, `sgValue_singleX_1_4`,
  `sgValue_singleX_4_1`, `sgValue_singleX_4_4`, `cover_exceptions_backward`,
  `conjCover_iff_inclusion`).
- `openprob_new.tex` (Section 5.2, lines 63–70): Conjecture `conj:preperiod`
  (`conjPreperiodBound`, `ConjPreperiod`, `conjPreperiod_period_ten`).
- `openprob_new.tex` (Section 5.3, lines 150–162): Conjecture `conj:k_odd` (`ConjKOdd`,
  `conjKOdd_one`) and small-board parity identity (`kCrossSgValue_emptyBoard_lt`).
- `openprob_new.tex` (Section 5.4, lines 170–190): Proposition `prop:circle`
  (`circular_chessboards_proposition`).
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Coverage of Regular Positions (`conj:cover`) -/

/-- Completeness conjecture for regular positions: the boards with at most one occupied cell and
Sprague–Grundy value at most `1` outside `IsRegular` are precisely `[1 X 1]`, `[1 X 4]`,
`[4 X 1]`, and `[4 X 4]`. -/
def ConjCover : Prop :=
  ∀ w : Board,
    (w.count true ≤ 1 ∧ sgValue w ≤ 1 ∧ ¬ IsRegular w) ↔
      (w = singleX 1 1 ∨ w = singleX 1 4 ∨ w = singleX 4 1 ∨ w = singleX 4 4)

/-- Definitional characterization of `ConjCover`. -/
@[simp]
theorem conjCover_iff :
    ConjCover ↔
      ∀ w : Board,
        (w.count true ≤ 1 ∧ sgValue w ≤ 1 ∧ ¬ IsRegular w) ↔
          (w = singleX 1 1 ∨ w = singleX 1 4 ∨ w = singleX 4 1 ∨ w = singleX 4 4) :=
  Iff.rfl

private theorem count_true_singleX (a b : ℕ) : (singleX a b).count true = 1 := by
  simp [singleX, emptyBoard, List.count_append, List.count_replicate]

private theorem singleX_inj {a₁ b₁ a₂ b₂ : ℕ} (h : singleX a₁ b₁ = singleX a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hlen : a₁ + 1 + b₁ = a₂ + 1 + b₂ := by
    simpa only [singleX_length] using congrArg List.length h
  have hget_ne (a b i : ℕ) (hi : i < a + 1 + b) (hne : i ≠ a) :
      (singleX a b)[i]'(by simp; omega) = false := by
    simp only [singleX, emptyBoard, List.append_assoc, List.getElem_append,
      List.length_replicate]
    split_ifs with h1 h2
    · simp
    · simp at h1 h2; omega
    · simp
  by_cases ha : a₁ = a₂
  · exact ⟨ha, by omega⟩
  · have h1 : (singleX a₁ b₁)[a₁]? = some true := by
      simp [singleX, emptyBoard, List.append_assoc]
    rw [h] at h1
    have h2 := hget_ne a₂ b₂ a₁ (by omega) ha
    rw [List.getElem?_eq_getElem (by simp; omega), h2] at h1
    cases h1

private theorem singleX_head? {a b : ℕ} (ha : 1 ≤ a) : (singleX a b).head? = some false := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp [singleX, emptyBoard, List.replicate_succ]

private theorem singleX_getLast? {a b : ℕ} (hb : 1 ≤ b) :
    (singleX a b).getLast? = some false := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [singleX_def, emptyBoard_def b'.succ, Nat.succ_eq_add_one, List.replicate_succ',
    ← List.append_assoc, List.getLast?_concat]

private theorem not_isRegular_singleX {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hchi : chi2 (a : ZMod 10) * chi2 (b : ZMod 10) = 0) :
    ¬ IsRegular (singleX a b) := by
  intro hreg
  have hAux : ∀ s : ℤ, s = 1 ∨ s = -1 → ¬ InRegular s (singleX a b) := by
    rintro s hs h
    rw [inRegular_iff] at h
    rcases h with h0 | h1 | hstar
    · rcases (inR0_iff s _).mp h0 with ⟨c, heq, _⟩
      have hc := congrArg (List.count true) heq
      rw [count_true_singleX] at hc
      simp [emptyBoard, List.count_replicate] at hc
    · rcases (inR1_iff s _).mp h1 with ⟨c, d, heq, hprod⟩
      obtain ⟨rfl, rfl⟩ := singleX_inj heq
      rw [hchi] at hprod
      rcases hs with rfl | rfl <;> cases hprod
    · have hh : (singleX a b).head? = some false := singleX_head? ha
      have hl : (singleX a b).getLast? = some false := singleX_getLast? hb
      rw [inRStar_iff] at hstar
      rcases hstar with ⟨_, x, ⟨_, heq | heq⟩ | ⟨_, heq⟩⟩ |
          ⟨_, x, ⟨_, heq | heq⟩ | ⟨_, heq⟩⟩ <;>
        rw [heq] at hh hl <;> simp at hh hl
  rw [isRegular_iff] at hreg
  rcases hreg with h1 | hm1
  · exact hAux 1 (Or.inl rfl) h1
  · exact hAux (-1) (Or.inr rfl) hm1

/-- Each of the four exceptional boards `[1 X 1]`, `[1 X 4]`, `[4 X 1]`, and `[4 X 4]` is valid,
contains exactly one `true` entry, and lies outside `IsRegular`. -/
theorem not_isRegular_cover_exceptions :
    (IsValidBoard (singleX 1 1) ∧ (singleX 1 1).count true = 1 ∧ ¬ IsRegular (singleX 1 1)) ∧
    (IsValidBoard (singleX 1 4) ∧ (singleX 1 4).count true = 1 ∧ ¬ IsRegular (singleX 1 4)) ∧
    (IsValidBoard (singleX 4 1) ∧ (singleX 4 1).count true = 1 ∧ ¬ IsRegular (singleX 4 1)) ∧
    (IsValidBoard (singleX 4 4) ∧ (singleX 4 4).count true = 1 ∧ ¬ IsRegular (singleX 4 4)) := by
  refine ⟨⟨isValidBoard_singleX 1 1, count_true_singleX 1 1,
      not_isRegular_singleX le_rfl le_rfl (by decide)⟩,
    ⟨isValidBoard_singleX 1 4, count_true_singleX 1 4,
      not_isRegular_singleX le_rfl (by omega) (by decide)⟩,
    ⟨isValidBoard_singleX 4 1, count_true_singleX 4 1,
      not_isRegular_singleX (by omega) le_rfl (by decide)⟩,
    ⟨isValidBoard_singleX 4 4, count_true_singleX 4 4,
      not_isRegular_singleX (by omega) (by omega) (by decide)⟩⟩

private theorem sgValue_betweenX_0_0_1 : sgValue (betweenX 0 0 1) = 0 := by
  have heq : (treblecrossGame (betweenX 0 0 1)).Equiv (treblecrossGame (emptyBoard 0)) := by
    simpa [betweenX, emptyBoard] using equiv_XX_emptyBoard (n := 1) le_rfl
  exact sgValue_eq_zero_of_equiv_zero (heq.trans equiv_emptyBoard_zero)

private theorem sgValue_betweenX_1_0_0 : sgValue (betweenX 1 0 0) = 0 := by
  have heq : (treblecrossGame (betweenX 1 0 0)).Equiv (treblecrossGame (emptyBoard 0)) := by
    simpa [betweenX, emptyBoard] using equiv_emptyBoard_XX (n := 1) le_rfl
  exact sgValue_eq_zero_of_equiv_zero (heq.trans equiv_emptyBoard_zero)

private theorem sgValue_ne_of_step_board {w v : Board} {s : ℕ}
    (hstep : Step w v) (hs : sgValue v = s) : sgValue w ≠ s := by
  obtain ⟨m, rfl⟩ := (step_iff w v).mp hstep
  exact sgValue_ne_of_step hs

private theorem isValidBoard_XX_singleX (m b : ℕ) :
    IsValidBoard ([true, true] ++ emptyBoard (m + 1) ++ [true] ++ emptyBoard b) := by
  rw [isValidBoard_iff,
    show [true, true] ++ emptyBoard (m + 1) ++ [true] ++ emptyBoard b =
      [true, true, false] ++ singleX m b by
      rw [emptyBoard_cons]; simp [singleX],
    hasThreeInARow_XX1_append]
  exact isValidBoard_singleX m b

/-- Exact Sprague–Grundy evaluation of the exceptional single-piece board `[1 X 1]`:
both legal moves reduce to the empty board `[0]`, so `sgValue (singleX 1 1) = 1`. -/
theorem sgValue_singleX_1_1 : sgValue (singleX 1 1) = 1 := by
  refine sgValue_eq_one_of_steps (fun m ↦ ?_) ?_
  · have hstep : Step (singleX 1 1) ((singleX 1 1).set m.1 true) := (step_iff _ _).mpr ⟨m, rfl⟩
    rw [step_singleX_iff] at hstep
    rcases hstep with ⟨a₁, a₂, ha, h⟩ | ⟨b₁, b₂, hb, h⟩
    · have : a₁ = 0 ∧ a₂ = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      rw [h, sgValue_betweenX_0_0_1]; decide
    · have : b₁ = 0 ∧ b₂ = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      rw [h, sgValue_betweenX_1_0_0]; decide
  · obtain ⟨m, hm⟩ := (step_iff _ _).mp
      (step_singleX_left (a := 1) (b := 1) (a₁ := 0) (a₂ := 0) rfl)
    exact ⟨m, by rw [hm, sgValue_betweenX_0_0_1]⟩

private theorem sgValue_betweenX_0_0_4 : sgValue (betweenX 0 0 4) = 0 := by
  have heq : (treblecrossGame (betweenX 0 0 4)).Equiv (treblecrossGame (emptyBoard 3)) := by
    simpa [betweenX, emptyBoard] using equiv_XX_emptyBoard (n := 4) (by omega)
  rw [sgValue_eq_of_equiv heq]
  exact (thm_main_SG_emptyBoard 3).1.mpr (Or.inr (Or.inr (Or.inl rfl)))

private theorem sgValue_singleX_1_0 : sgValue (singleX 1 0) = 1 := by
  have hstar : InRStar (-1) (singleX 1 0) :=
    (inRStar_iff _ _).mpr (Or.inr ⟨rfl, 1, Or.inl ⟨rfl, Or.inr (singleX_zero_right 1)⟩⟩)
  have hreg : InRegular (-1) (singleX 1 0) := (inRegular_iff _ _).mpr (Or.inr (Or.inr hstar))
  simpa using thm_main_SG (Or.inr rfl) hreg

private theorem sgValue_singleX_0_2 : sgValue (singleX 0 2) = 1 := by
  have hr1 : InR1 (-1) (singleX 0 2) := (inR1_iff _ _).mpr ⟨0, 2, rfl, by decide⟩
  have hreg : InRegular (-1) (singleX 0 2) := (inRegular_iff _ _).mpr (Or.inr (Or.inl hr1))
  simpa using thm_main_SG (Or.inr rfl) hreg

private theorem sgValue_singleX_2_0 : sgValue (singleX 2 0) = 1 := by
  have hr1 : InR1 (-1) (singleX 2 0) := (inR1_iff _ _).mpr ⟨2, 0, rfl, by decide⟩
  have hreg : InRegular (-1) (singleX 2 0) := (inRegular_iff _ _).mpr (Or.inr (Or.inl hr1))
  simpa using thm_main_SG (Or.inr rfl) hreg

/-- Exact Sprague–Grundy evaluation of the exceptional single-piece board `[1 X 4]`. -/
theorem sgValue_singleX_1_4 : sgValue (singleX 1 4) = 1 := by
  refine sgValue_eq_one_of_steps (fun m ↦ ?_) ?_
  · have hstep : Step (singleX 1 4) ((singleX 1 4).set m.1 true) := (step_iff _ _).mpr ⟨m, rfl⟩
    rw [step_singleX_iff] at hstep
    rcases hstep with ⟨a₁, a₂, ha, h⟩ | ⟨b₁, b₂, hb, h⟩
    · have : a₁ = 0 ∧ a₂ = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      rw [h, sgValue_betweenX_0_0_4]; decide
    · rw [h]
      have hb1 : b₁ ≤ 3 := by omega
      interval_cases b₁
      · have hb2 : b₂ = 3 := by omega
        subst hb2
        have heq : (treblecrossGame (betweenX 1 0 3)).Equiv
            (treblecrossGame (emptyBoard 0) + treblecrossGame (emptyBoard 2)) := by
          simpa [betweenX] using equiv_append_XX_append (a := 1) (b := 3) le_rfl (by omega)
        rw [sgValue_eq_xor_of_equiv_add heq]
        have h0 : sgValue (emptyBoard 0) = 0 :=
          (thm_main_SG_emptyBoard 0).1.mpr (Or.inl rfl)
        have h2 : sgValue (emptyBoard 2) = 0 :=
          (thm_main_SG_emptyBoard 2).1.mpr (Or.inr (Or.inl rfl))
        rw [h0, h2]; decide
      · have hb2 : b₂ = 2 := by omega
        subst hb2
        have heq : (treblecrossGame (betweenX 1 1 2)).Equiv
            (treblecrossGame (singleX 1 0) + treblecrossGame (singleX 0 2)) := by
          simpa [betweenX, emptyBoard_one] using equiv_singleX_X1X_append 1 2
        rw [sgValue_eq_xor_of_equiv_add heq, sgValue_singleX_1_0, sgValue_singleX_0_2]
        decide
      · have hb2 : b₂ = 1 := by omega
        subst hb2
        have hv : IsValidBoard (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
            emptyBoard 2 ++ [true] ++ emptyBoard 1) := by
          simpa [List.append_assoc] using isValidBoard_XX_singleX 1 1
        have hstep' := step_betweenX_left (a := 1) (m := 2) (b := 1) (a₁ := 0) (a₂ := 0) rfl hv
        have heq : (treblecrossGame (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
            emptyBoard 2 ++ [true] ++ emptyBoard 1)).Equiv (treblecrossGame (singleX 1 1)) := by
          simpa [List.append_assoc] using equiv_XX_emptyBoard_X (m := 2) (b := 1) (by omega)
        exact sgValue_ne_of_step_board hstep' ((sgValue_eq_of_equiv heq).trans sgValue_singleX_1_1)
      · have hb2 : b₂ = 0 := by omega
        subst hb2
        have hv : IsValidBoard (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
            emptyBoard 3 ++ [true] ++ emptyBoard 0) := by
          simpa [List.append_assoc] using isValidBoard_XX_singleX 2 0
        have hstep' := step_betweenX_left (a := 1) (m := 3) (b := 0) (a₁ := 0) (a₂ := 0) rfl hv
        have heq : (treblecrossGame (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
            emptyBoard 3 ++ [true] ++ emptyBoard 0)).Equiv (treblecrossGame (singleX 2 0)) := by
          simpa [List.append_assoc] using equiv_XX_emptyBoard_X (m := 3) (b := 0) (by omega)
        exact sgValue_ne_of_step_board hstep' ((sgValue_eq_of_equiv heq).trans sgValue_singleX_2_0)
  · obtain ⟨m, hm⟩ := (step_iff _ _).mp
      (step_singleX_left (a := 1) (b := 4) (a₁ := 0) (a₂ := 0) rfl)
    exact ⟨m, by rw [hm, sgValue_betweenX_0_0_4]⟩

/-- Exact Sprague–Grundy evaluation of the exceptional single-piece board `[4 X 1]`. -/
theorem sgValue_singleX_4_1 : sgValue (singleX 4 1) = 1 := by
  rw [← sgValue_reverse, singleX_reverse]
  exact sgValue_singleX_1_4

private theorem sgValue_betweenX_3_0_4 : sgValue (betweenX 3 0 4) = 0 := by
  have heq : (treblecrossGame (betweenX 3 0 4)).Equiv
      (treblecrossGame (emptyBoard 2) + treblecrossGame (emptyBoard 3)) := by
    simpa [betweenX] using equiv_append_XX_append (a := 3) (b := 4) (by omega) (by omega)
  rw [sgValue_eq_xor_of_equiv_add heq]
  have h2 : sgValue (emptyBoard 2) = 0 := (thm_main_SG_emptyBoard 2).1.mpr (Or.inr (Or.inl rfl))
  have h3 : sgValue (emptyBoard 3) = 0 :=
    (thm_main_SG_emptyBoard 3).1.mpr (Or.inr (Or.inr (Or.inl rfl)))
  rw [h2, h3]; decide

private theorem sgValue_betweenX_four_left_ne_one {a₁ a₂ : ℕ} (ha : a₁ + a₂ + 1 = 4) :
    sgValue (betweenX a₁ a₂ 4) ≠ 1 := by
  have ha1 : a₁ ≤ 3 := by omega
  interval_cases a₁
  · have ha2 : a₂ = 3 := by omega
    subst ha2
    have hv : IsValidBoard (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
        emptyBoard 2 ++ [true] ++ emptyBoard 4) := by
      simpa [List.append_assoc] using isValidBoard_XX_singleX 1 4
    have hstep' := step_betweenX_middle (a := 0) (m := 3) (b := 4) (m₁ := 0) (m₂ := 2) rfl hv
    have heq : (treblecrossGame (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
        emptyBoard 2 ++ [true] ++ emptyBoard 4)).Equiv (treblecrossGame (singleX 1 4)) := by
      simpa [List.append_assoc] using equiv_XX_emptyBoard_X (m := 2) (b := 4) (by omega)
    exact sgValue_ne_of_step_board hstep' ((sgValue_eq_of_equiv heq).trans sgValue_singleX_1_4)
  · have ha2 : a₂ = 2 := by omega
    subst ha2
    have hv : IsValidBoard (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
        emptyBoard 2 ++ [true] ++ emptyBoard 4) := by
      simpa [List.append_assoc] using isValidBoard_XX_singleX 1 4
    have hstep' := step_betweenX_left (a := 1) (m := 2) (b := 4) (a₁ := 0) (a₂ := 0) rfl hv
    have heq : (treblecrossGame (emptyBoard 0 ++ [true] ++ emptyBoard 0 ++ [true] ++
        emptyBoard 2 ++ [true] ++ emptyBoard 4)).Equiv (treblecrossGame (singleX 1 4)) := by
      simpa [List.append_assoc] using equiv_XX_emptyBoard_X (m := 2) (b := 4) (by omega)
    exact sgValue_ne_of_step_board hstep' ((sgValue_eq_of_equiv heq).trans sgValue_singleX_1_4)
  · have ha2 : a₂ = 1 := by omega
    subst ha2
    have hv : IsValidBoard (emptyBoard 2 ++ [true] ++ emptyBoard 1 ++ [true] ++
        emptyBoard 0 ++ [true] ++ emptyBoard 3) := by
      rw [isValidBoard_iff,
        show emptyBoard 2 ++ [true] ++ emptyBoard 1 ++ [true] ++ emptyBoard 0 ++ [true] ++
            emptyBoard 3 =
          singleX 2 0 ++ [false, true, true, false] ++ emptyBoard 2 by
          rw [emptyBoard_one, emptyBoard_cons 2]; simp [singleX],
        hasThreeInARow_append_1XX1_append]
      rintro (h | h)
      · exact isValidBoard_singleX 2 0 h
      · exact isValidBoard_emptyBoard 2 h
    have hstep' := step_betweenX_right (a := 2) (m := 1) (b := 4) (b₁ := 0) (b₂ := 3) rfl hv
    have heq : (treblecrossGame (emptyBoard 2 ++ [true] ++ emptyBoard 1 ++ [true] ++
        emptyBoard 0 ++ [true] ++ emptyBoard 3)).Equiv
        (treblecrossGame (singleX 2 0) + treblecrossGame (emptyBoard 2)) := by
      simpa [List.append_assoc] using equiv_mid_XX_singleX (a := 2) (m := 1) (b := 3) le_rfl
        (by omega)
    have hval : sgValue (emptyBoard 2 ++ [true] ++ emptyBoard 1 ++ [true] ++
        emptyBoard 0 ++ [true] ++ emptyBoard 3) = 1 := by
      rw [sgValue_eq_xor_of_equiv_add heq, sgValue_singleX_2_0,
        (thm_main_SG_emptyBoard 2).1.mpr (Or.inr (Or.inl rfl))]
      decide
    exact sgValue_ne_of_step_board hstep' hval
  · have ha2 : a₂ = 0 := by omega
    subst ha2
    rw [sgValue_betweenX_3_0_4]; decide

/-- Exact Sprague–Grundy evaluation of the exceptional single-piece board `[4 X 4]`. -/
theorem sgValue_singleX_4_4 : sgValue (singleX 4 4) = 1 := by
  refine sgValue_eq_one_of_steps (fun m ↦ ?_) ?_
  · have hstep : Step (singleX 4 4) ((singleX 4 4).set m.1 true) := (step_iff _ _).mpr ⟨m, rfl⟩
    rw [step_singleX_iff] at hstep
    rcases hstep with ⟨a₁, a₂, ha, h⟩ | ⟨b₁, b₂, hb, h⟩
    · rw [h]
      exact sgValue_betweenX_four_left_ne_one ha
    · rw [h, ← sgValue_reverse, betweenX_reverse]
      exact sgValue_betweenX_four_left_ne_one (by omega)
  · obtain ⟨m, hm⟩ := (step_iff _ _).mp
      (step_singleX_left (a := 4) (b := 4) (a₁ := 3) (a₂ := 0) rfl)
    exact ⟨m, by rw [hm, sgValue_betweenX_3_0_4]⟩

/-- Verification of the reverse direction of `ConjCover`: each of `[1 X 1]`, `[1 X 4]`,
`[4 X 1]`, and `[4 X 4]` has at most one `X`, Sprague–Grundy value at most `1`, and lies outside
`IsRegular`. -/
theorem cover_exceptions_backward (w : Board)
    (hw : w = singleX 1 1 ∨ w = singleX 1 4 ∨ w = singleX 4 1 ∨ w = singleX 4 4) :
    w.count true ≤ 1 ∧ sgValue w ≤ 1 ∧ ¬ IsRegular w := by
  obtain ⟨⟨_, hc1, hnr1⟩, ⟨_, hc2, hnr2⟩, ⟨_, hc3, hnr3⟩, ⟨_, hc4, hnr4⟩⟩ :=
    not_isRegular_cover_exceptions
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨by omega, by rw [sgValue_singleX_1_1], hnr1⟩
  · exact ⟨by omega, by rw [sgValue_singleX_1_4], hnr2⟩
  · exact ⟨by omega, by rw [sgValue_singleX_4_1], hnr3⟩
  · exact ⟨by omega, by rw [sgValue_singleX_4_4], hnr4⟩

/-- Equivalence between `ConjCover` and the forward inclusion statement characterizing
non-regular single-piece boards with `sgValue ≤ 1`. -/
theorem conjCover_iff_inclusion :
    ConjCover ↔
      ∀ w : Board, w.count true ≤ 1 → sgValue w ≤ 1 →
        IsRegular w ∨ w = singleX 1 1 ∨ w = singleX 1 4 ∨ w = singleX 4 1 ∨ w = singleX 4 4 := by
  rw [conjCover_iff]
  constructor
  · intro h w hc hg
    by_cases hr : IsRegular w
    · exact Or.inl hr
    · exact Or.inr ((h w).mp ⟨hc, hg, hr⟩)
  · intro h w
    refine ⟨fun ⟨hc, hg, hnr⟩ ↦ ?_, cover_exceptions_backward w⟩
    rcases h w hc hg with hr | hex
    · exact False.elim (hnr hr)
    · exact hex

/-- Conjecture `conj:cover` (`openprob_new.tex`, lines 14–21, `arXiv:2604.16759v2`) stated on the
domain `a, b ≥ 2`: every single-piece board `[a X b]` with `a, b ≥ 2` and `sgValue ≤ 1` outside
`IsRegular` is `[4 X 4]`. -/
def ConjCoverGeTwo : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    ((sgValue (singleX a b) ≤ 1 ∧ ¬ IsRegular (singleX a b)) ↔ (a = 4 ∧ b = 4))

/-- Definitional characterization of `ConjCoverGeTwo`. -/
@[simp]
theorem conjCoverGeTwo_iff :
    ConjCoverGeTwo ↔
      ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
        ((sgValue (singleX a b) ≤ 1 ∧ ¬ IsRegular (singleX a b)) ↔ (a = 4 ∧ b = 4)) :=
  Iff.rfl

/-- The full coverage conjecture `ConjCover` implies the `a, b ≥ 2` restriction
`ConjCoverGeTwo`. -/
theorem conjCover_implies_geTwo (h : ConjCover) : ConjCoverGeTwo := by
  intro a b ha hb
  constructor
  · rintro ⟨hg, hnr⟩
    have hex := (h (singleX a b)).mp ⟨by rw [count_true_singleX], hg, hnr⟩
    rcases hex with heq | heq | heq | heq
    · obtain ⟨rfl, rfl⟩ := singleX_inj heq; omega
    · obtain ⟨rfl, rfl⟩ := singleX_inj heq; omega
    · obtain ⟨rfl, rfl⟩ := singleX_inj heq; omega
    · exact singleX_inj heq
  · rintro ⟨rfl, rfl⟩
    have hbwd := cover_exceptions_backward (singleX 4 4) (Or.inr (Or.inr (Or.inr rfl)))
    exact ⟨hbwd.2.1, hbwd.2.2⟩

/-- Boundary clarification for the Remark following `conj:cover` (`openprob_new.tex`, lines 23–27):
`[1 X 0] = [1 X]` has `χ₂(1) * χ₂(0) = 0` and therefore lies outside $R_{-1}^{(1)}$, while still
belonging to the exceptional boundary class $R_{-1}^* \subset R$ with Sprague–Grundy value `1`. -/
theorem inRegular_singleX_1_0 :
    InRegular (-1) (singleX 1 0) ∧ ¬ InR1 (-1) (singleX 1 0) ∧ sgValue (singleX 1 0) = 1 := by
  have hstar : InRStar (-1) (singleX 1 0) :=
    (inRStar_iff _ _).mpr (Or.inr ⟨rfl, 1, Or.inl ⟨rfl, Or.inr (singleX_zero_right 1)⟩⟩)
  refine ⟨(inRegular_iff _ _).mpr (Or.inr (Or.inr hstar)), ?_, sgValue_singleX_1_0⟩
  intro hr1
  rcases (inR1_iff _ _).mp hr1 with ⟨c, d, heq, hprod⟩
  obtain ⟨rfl, rfl⟩ := singleX_inj heq
  exact absurd hprod (by decide)

/-! ### 2. Asymptotic Periodicity of Single-Piece Positions (`conj:preperiod`) -/

/-- Conjectured preperiod threshold $b_a$ for the single-piece Sprague–Grundy sequence
$\mathcal{G}([a X b])$, equal to `5` when `a = 1` or `a = 4` and `0` otherwise. -/
@[expose] def conjPreperiodBound (a : ℕ) : ℕ :=
  if a = 1 ∨ a = 4 then 5 else 0

/-- Preperiod threshold evaluation at `a = 1`. -/
@[simp]
theorem conjPreperiodBound_one : conjPreperiodBound 1 = 5 := by decide

/-- Preperiod threshold evaluation at `a = 4`. -/
@[simp]
theorem conjPreperiodBound_four : conjPreperiodBound 4 = 5 := by decide

/-- Asymptotic half-period inversion conjecture for single-piece boards `[a X b]`: for all
`b > conjPreperiodBound a`, shifting `b` by `5` flips the Sprague–Grundy value by `^^^ 1`. -/
def ConjPreperiod : Prop :=
  ∀ a b : ℕ, conjPreperiodBound a < b → sgValue (singleX a (b + 5)) = sgValue (singleX a b) ^^^ 1

/-- Definitional characterization of `ConjPreperiod`. -/
@[simp]
theorem conjPreperiod_iff :
    ConjPreperiod ↔
      ∀ a b : ℕ, conjPreperiodBound a < b →
        sgValue (singleX a (b + 5)) = sgValue (singleX a b) ^^^ 1 :=
  Iff.rfl

/-- Applying the half-period nim-sum inversion twice yields eventual period `10` for
single-piece boards `[a X b]`. -/
theorem conjPreperiod_period_ten (h : ConjPreperiod) {a b : ℕ}
    (hb : conjPreperiodBound a < b) :
    sgValue (singleX a (b + 10)) = sgValue (singleX a b) := by
  have h1 := h a (b + 5) (by omega)
  have h2 := h a b hb
  rw [show b + 10 = (b + 5) + 5 by omega, h1, h2, Nat.xor_assoc]
  simp

/-! ### 3. Generalized Odd $k$-Cross Conjecture (`conj:k_odd`) and Small-Board Parity -/

/-- Generalized odd $k$-cross empty-board conjecture for $k = 2m + 1$ ($m \ge 1$): all empty
boards have Sprague–Grundy value at most `1` and satisfy half-period shift and reflection laws
modulo `m % 2`. -/
def ConjKOdd (m : ℕ) : Prop :=
  1 ≤ m →
    (∀ a : ℕ, kCrossSgValue (2 * m + 1) (emptyBoard a) ≤ 1) ∧
    (∀ a : ℕ, kCrossSgValue (2 * m + 1) (emptyBoard (2 + 3 * m + a)) =
      kCrossSgValue (2 * m + 1) (emptyBoard a) ^^^ (m % 2)) ∧
    (∀ a : ℕ, a ≤ 2 + 5 * m →
      kCrossSgValue (2 * m + 1) (emptyBoard (2 + 5 * m - a)) =
        kCrossSgValue (2 * m + 1) (emptyBoard a) ^^^ (m % 2))

/-- Definitional characterization of `ConjKOdd`. -/
theorem conjKOdd_iff (m : ℕ) :
    ConjKOdd m ↔
      (1 ≤ m →
        (∀ a : ℕ, kCrossSgValue (2 * m + 1) (emptyBoard a) ≤ 1) ∧
        (∀ a : ℕ, kCrossSgValue (2 * m + 1) (emptyBoard (2 + 3 * m + a)) =
          kCrossSgValue (2 * m + 1) (emptyBoard a) ^^^ (m % 2)) ∧
        (∀ a : ℕ, a ≤ 2 + 5 * m →
          kCrossSgValue (2 * m + 1) (emptyBoard (2 + 5 * m - a)) =
            kCrossSgValue (2 * m + 1) (emptyBoard a) ^^^ (m % 2))) :=
  Iff.rfl

/-- Verification of the generalized odd $k$-cross recurrence at $m = 1$ ($k = 3$) via the main
Sprague–Grundy theorem for Inverse Treblecross. -/
theorem conjKOdd_one : ConjKOdd 1 := by
  rw [conjKOdd_iff]
  intro _
  simp only [Nat.mul_one, kCrossSgValue_three, Nat.reduceAdd]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ha ↦ ?_⟩
  · rw [thm_main_SG_chi1]
    split_ifs <;> omega
  · rw [thm_main_SG_chi1 (5 + a), thm_main_SG_chi1 a]
    have hshift : chi1 ((5 + a : ℕ) : ZMod 10) = -chi1 (a : ZMod 10) := by
      rw [Nat.cast_add, show ((5 : ℕ) : ZMod 10) = 5 by rfl]
      exact (proposition_2_1 (a : ZMod 10) 0).2.1
    rw [hshift]
    rcases chi1_eq_one_or_neg_one (a : ZMod 10) with hc | hc <;> simp [hc]
  · rw [thm_main_SG_chi1 (7 - a), thm_main_SG_chi1 a]
    interval_cases a <;> decide

private theorem kCrossSgValue_eq_zero_of_forall_step {k : ℕ} {w : Board}
    (h : ∀ m : LegalKMove k w, kCrossSgValue k (w.set m.1 true) ≠ 0) :
    kCrossSgValue k w = 0 := by
  have hg : (inverseKCrossGame k w).grundy = (0 : Ordinal.{0}) := by
    rw [inverseKCrossGame_def, PGame.grundy_mk, Ordinal.mex_eq_iff]
    refine ⟨?_, fun b hb ↦ False.elim (hb.not_ge zero_le)⟩
    rintro ⟨m, hm⟩
    apply h m
    have hm' :
        (inverseKCrossGame k (w.set m.1 true)).grundy = ((0 : ℕ) : Ordinal.{0}) := by
      simpa using hm
    rw [← natCast_kCrossSgValue, Nat.cast_inj] at hm'
    exact hm'
  rw [← natCast_kCrossSgValue, ← Nat.cast_zero (R := Ordinal.{0}), Nat.cast_inj] at hg
  exact hg

private theorem kCrossSgValue_eq_one_of_steps {k : ℕ} {w : Board}
    (hne : ∀ m : LegalKMove k w, kCrossSgValue k (w.set m.1 true) ≠ 1)
    (hex : ∃ m : LegalKMove k w, kCrossSgValue k (w.set m.1 true) = 0) :
    kCrossSgValue k w = 1 := by
  have hg : (inverseKCrossGame k w).grundy = (1 : Ordinal.{0}) := by
    rw [inverseKCrossGame_def, PGame.grundy_mk, Ordinal.mex_eq_iff]
    constructor
    · rintro ⟨m, hm⟩
      apply hne m
      have hm' :
          (inverseKCrossGame k (w.set m.1 true)).grundy = ((1 : ℕ) : Ordinal.{0}) := by
        simpa using hm
      rw [← natCast_kCrossSgValue, Nat.cast_inj] at hm'
      exact hm'
    · intro b hb
      have hb0 : b = 0 := Order.lt_one_iff.mp hb
      subst hb0
      rcases hex with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      change (inverseKCrossGame k (w.set m.1 true)).grundy = 0
      rw [← natCast_kCrossSgValue, hm, Nat.cast_zero]
  rw [← natCast_kCrossSgValue, ← Nat.cast_one (R := Ordinal.{0}), Nat.cast_inj] at hg
  exact hg

private theorem emptyCount_set_true {w : Board} (i : Fin w.length) (hi : w[i] = false) :
    emptyCount (w.set i true) + 1 = emptyCount w := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons b ws ih =>
    cases i using Fin.cases with
    | zero =>
      subst hi
      rw [Fin.val_zero, List.set_cons_zero, emptyCount_cons, emptyCount_cons]
      simp
    | succ j =>
      have hlt := ih j hi
      simp only [Fin.val_succ, List.set_cons_succ]
      rw [emptyCount_cons, emptyCount_cons]
      omega

private theorem exists_getElem_eq_false_of_emptyCount_pos {w : Board} (h : 0 < emptyCount w) :
    ∃ i : Fin w.length, w[i] = false := by
  induction w with
  | nil => simp at h
  | cons b ws ih =>
    cases b
    · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
    · rw [emptyCount_cons] at h
      have h' : 0 < emptyCount ws := by simpa using h
      obtain ⟨j, hj⟩ := ih h'
      exact ⟨j.succ, by simpa using hj⟩

private theorem not_hasKInARow_of_length_lt {k : ℕ} {w : Board} (hw : w.length < k) :
    ¬ HasKInARow k w := by
  rintro ⟨i, hi, _⟩
  omega

private theorem kCrossSgValue_lt (k n : ℕ) :
    ∀ w : Board, emptyCount w = n → w.length < k → kCrossSgValue k w = n % 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hcnt hlen
    by_cases hpar : n % 2 = 0
    · rw [hpar]
      apply kCrossSgValue_eq_zero_of_forall_step
      intro m
      have hcnt' : emptyCount (w.set m.1 true) + 1 = n :=
        hcnt ▸ emptyCount_set_true m.1 m.2.1
      have hih := ih (emptyCount (w.set m.1 true)) (by omega)
        (w.set m.1 true) rfl (by simpa using hlen)
      rw [hih]
      omega
    · have hn1 : n % 2 = 1 := by omega
      have hpos : 0 < emptyCount w := by omega
      obtain ⟨i, hi⟩ := exists_getElem_eq_false_of_emptyCount_pos hpos
      have hm0 : LegalKMove k w :=
        ⟨i, hi, not_hasKInARow_of_length_lt (by simpa using hlen)⟩
      have hcnt0 : emptyCount (w.set hm0.1 true) + 1 = n :=
        hcnt ▸ emptyCount_set_true hm0.1 hm0.2.1
      have hih0 := ih (emptyCount (w.set hm0.1 true)) (by omega)
        (w.set hm0.1 true) rfl (by simpa using hlen)
      rw [hn1]
      refine kCrossSgValue_eq_one_of_steps (fun m ↦ ?_) ⟨hm0, ?_⟩
      · have hcnt' : emptyCount (w.set m.1 true) + 1 = n :=
          hcnt ▸ emptyCount_set_true m.1 m.2.1
        have hih := ih (emptyCount (w.set m.1 true)) (by omega)
          (w.set m.1 true) rfl (by simpa using hlen)
        rw [hih]
        omega
      · rw [hih0]
        omega

/-- Small-board parity theorem for Inverse $k$-cross: whenever `a < k`, no move can form `k`
consecutive `X`s, so every empty cell may be played freely and `kCrossSgValue k (emptyBoard a) =
a % 2`. -/
theorem kCrossSgValue_emptyBoard_lt {k a : ℕ} (hk : a < k) :
    kCrossSgValue k (emptyBoard a) = a % 2 :=
  kCrossSgValue_lt k a (emptyBoard a) (emptyCount_emptyBoard a) (by simpa using hk)

/-! ### 4. Circular Chessboards Proposition -/

private theorem rotate_append_length {α : Type*} (xs ys : List α) :
    (xs ++ ys).rotate xs.length = ys ++ xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    simp [List.length_cons, List.rotate_cons_succ, List.append_assoc, ih]

private theorem circSgValue_set_emptyBoard {l : ℕ} (p : CircLegalMove (emptyBoard l)) :
    circSgValue ((emptyBoard l).set p.1 true) = circSgValue (true :: emptyBoard (l - 1)) := by
  rcases p with ⟨⟨k, hk'⟩, _⟩
  have hk : k < l := by simpa using hk'
  have hset : (emptyBoard l).set k true =
      emptyBoard k ++ ([true] ++ emptyBoard (l - 1 - k)) := by
    rw [set_emptyBoard hk, singleX_def, List.append_assoc]
  have hrot' := rotate_append_length (emptyBoard k) ([true] ++ emptyBoard (l - 1 - k))
  rw [emptyBoard_length k] at hrot'
  have hrot : ((emptyBoard l).set k true).rotate k = true :: emptyBoard (l - 1) := by
    rw [hset, hrot']
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
    rw [← emptyBoard_add]
    exact congrArg emptyBoard (by omega)
  change circSgValue ((emptyBoard l).set k true) = _
  rw [← circSgValue_rotate _ k, hrot]

private theorem emptyBoard_getElem?_ne_true : ∀ (m j : ℕ), (emptyBoard m)[j]? ≠ some true
  | 0, _ => by simp
  | m + 1, 0 => by
    rw [emptyBoard_pred_cons (Nat.succ_pos m)]
    simp
  | m + 1, j + 1 => by
    rw [emptyBoard_pred_cons (Nat.succ_pos m), Nat.succ_sub_one, List.getElem?_cons_succ]
    exact emptyBoard_getElem?_ne_true m j

private theorem getElem?_eq_some_true_of_mod {w : Board} {k : ℕ} (hk : k < w.length)
    {hmod : k % w.length < w.length} (he : w[k % w.length] = true) :
    w[k]? = some true := by
  rw [← Nat.mod_eq_of_lt hk, List.getElem?_eq_getElem hmod, he]

private theorem not_circHasThreeInARow_true_emptyBoard (m : ℕ) :
    ¬ CircHasThreeInARow (true :: emptyBoard m) := by
  rw [circHasThreeInARow_iff]
  rintro ⟨hlen, i, hi, _, _, _, e0, e1, _⟩
  have e0' := getElem?_eq_some_true_of_mod hi e0
  rcases i with _ | i'
  · have e1' := getElem?_eq_some_true_of_mod (k := 1) (by simp at hlen ⊢; omega) e1
    rw [List.getElem?_cons_succ] at e1'
    exact emptyBoard_getElem?_ne_true m 0 e1'
  · rw [List.getElem?_cons_succ] at e0'
    exact emptyBoard_getElem?_ne_true m i' e0'

private theorem getElem?_1XX1_emptyBoard_eq_true {m j : ℕ}
    (ht : ([false, true, true, false] ++ emptyBoard m)[j]? = some true) :
    j = 1 ∨ j = 2 := by
  rcases j with _ | _ | _ | _ | j'
  · cases ht
  · exact Or.inl rfl
  · exact Or.inr rfl
  · cases ht
  · change (emptyBoard m)[j']? = some true at ht
    exact False.elim (emptyBoard_getElem?_ne_true m j' ht)

private theorem not_circHasThreeInARow_1XX1_emptyBoard (m : ℕ) :
    ¬ CircHasThreeInARow ([false, true, true, false] ++ emptyBoard m) := by
  rw [circHasThreeInARow_iff]
  rintro ⟨_, i, hi, _, _, _, e0, e1, e2⟩
  have e0' := getElem?_eq_some_true_of_mod hi e0
  rcases getElem?_1XX1_emptyBoard_eq_true e0' with rfl | rfl
  · have e2' := getElem?_eq_some_true_of_mod (k := 3) (by simp) e2
    cases e2'
  · have e1' := getElem?_eq_some_true_of_mod (k := 3) (by simp) e1
    cases e1'

private theorem getElem?_1XX1_singleX_eq_true {a b j : ℕ}
    (ht : ([false, true, true, false] ++ singleX a b)[j]? = some true) :
    j = 1 ∨ j = 2 ∨ j = 4 + a := by
  rcases j with _ | _ | _ | _ | j'
  · cases ht
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · cases ht
  · change (singleX a b)[j']? = some true at ht
    rw [singleX_def] at ht
    by_cases h1 : j' < a
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)] at ht
      exact False.elim (emptyBoard_getElem?_ne_true a j' ht)
    · by_cases h2 : j' = a
      · exact Or.inr (Or.inr (by omega))
      · have hge : (emptyBoard a ++ [true]).length ≤ j' := by simp; omega
        rw [List.getElem?_append_right hge] at ht
        exact False.elim (emptyBoard_getElem?_ne_true b _ ht)

private theorem not_circHasThreeInARow_1XX1_singleX (a b : ℕ) :
    ¬ CircHasThreeInARow ([false, true, true, false] ++ singleX a b) := by
  rw [circHasThreeInARow_iff]
  rintro ⟨_, i, hi, _, _, _, e0, e1, e2⟩
  have e0' := getElem?_eq_some_true_of_mod hi e0
  rcases getElem?_1XX1_singleX_eq_true e0' with rfl | rfl | rfl
  · have e2' := getElem?_eq_some_true_of_mod (k := 3) (by simp) e2
    cases e2'
  · have e1' := getElem?_eq_some_true_of_mod (k := 3) (by simp) e1
    cases e1'
  · have hlen' : ([false, true, true, false] ++ singleX a b).length = 5 + a + b := by
      simp; omega
    have e1' : ([false, true, true, false] ++ singleX a b)[(4 + a + 1) % (5 + a + b)]? =
        some true := by
      rw [← hlen', List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), e1]
    have hm : (4 + a + 1) % (5 + a + b) = if b = 0 then 0 else 5 + a := by
      split_ifs with hb
      · rw [hb, show 4 + a + 1 = 5 + a by omega, show 5 + a + 0 = 5 + a by omega, Nat.mod_self]
      · rw [show 4 + a + 1 = 5 + a by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hm] at e1'
    split_ifs at e1'
    · cases e1'
    · rcases getElem?_1XX1_singleX_eq_true e1' with h | h | h <;> omega

private theorem getElem?_X1XX1_emptyBoard_eq_true {m j : ℕ}
    (ht : ([true, false, true, true, false] ++ emptyBoard m)[j]? = some true) :
    j = 0 ∨ j = 2 ∨ j = 3 := by
  rcases j with _ | _ | _ | _ | _ | j'
  · exact Or.inl rfl
  · cases ht
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · cases ht
  · change (emptyBoard m)[j']? = some true at ht
    exact False.elim (emptyBoard_getElem?_ne_true m j' ht)

private theorem not_circHasThreeInARow_X1XX1_emptyBoard (m : ℕ) :
    ¬ CircHasThreeInARow ([true, false, true, true, false] ++ emptyBoard m) := by
  rw [circHasThreeInARow_iff]
  rintro ⟨_, i, hi, _, _, _, e0, e1, e2⟩
  have e0' := getElem?_eq_some_true_of_mod hi e0
  rcases getElem?_X1XX1_emptyBoard_eq_true e0' with rfl | rfl | rfl
  · have e1' := getElem?_eq_some_true_of_mod (k := 1) (by simp) e1
    cases e1'
  · have e2' := getElem?_eq_some_true_of_mod (k := 4) (by simp) e2
    cases e2'
  · have e1' := getElem?_eq_some_true_of_mod (k := 4) (by simp) e1
    cases e1'

private theorem circSgValue_emptyBoard_three : circSgValue (emptyBoard 3) = 0 := by
  apply circSgValue_eq_zero_of_forall_step
  intro p
  rw [circSgValue_set_emptyBoard p]
  have hempty : IsEmpty (CircLegalMove [true, true, false]) := by
    refine ⟨fun q ↦ ?_⟩
    have hq := q.1.2
    simp only [List.length_cons, List.length_nil] at hq
    interval_cases hval : q.1.1
    · have h0 : ([true, true, false])[0] = false := by simpa [hval] using q.2.1
      cases h0
    · have h0 : ([true, true, false])[1] = false := by simpa [hval] using q.2.1
      cases h0
    · apply q.2.2
      have hset : ([true, true, false]).set q.1 true = [true, true, true] := by
        simp [hval]
      rw [hset]
      decide
  have hzero : circSgValue (([true, false, false] : Board).set 1 true) = 0 :=
    circSgValue_eq_zero_of_isEmpty hempty
  let m : CircLegalMove [true, false, false] :=
    mkCircLegalMove 1 (by decide) rfl (by decide)
  exact circSgValue_ne_of_step (m := m) hzero

private theorem circSgValue_emptyBoard_mod_three_seven {l : ℕ} (hl7 : 7 ≤ l)
    (hmod : l % 10 = 3 ∨ l % 10 = 7) :
    circSgValue (emptyBoard l) = 0 := by
  apply circSgValue_eq_zero_of_forall_step
  intro p
  rw [circSgValue_set_emptyBoard p]
  let w : Board := [false, true, false, false] ++ emptyBoard (l - 4)
  have hrot : w.rotate 1 = true :: emptyBoard (l - 1) := by
    dsimp only [w]
    rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
    rw [show false :: false :: (emptyBoard (l - 4) ++ [false]) =
        emptyBoard 2 ++ emptyBoard (l - 4) ++ emptyBoard 1 from rfl,
      ← emptyBoard_add, ← emptyBoard_add]
    exact congrArg emptyBoard (by omega)
  rw [← hrot, circSgValue_rotate]
  have hset : w.set 2 true = [false, true, true, false] ++ emptyBoard (l - 4) := rfl
  let hm : CircLegalMove w :=
    mkCircLegalMove 2 (by simp [w]) rfl
      (by rw [hset]; exact not_circHasThreeInARow_1XX1_emptyBoard (l - 4))
  have hzero : circSgValue (w.set hm.1 true) = 0 := by
    rw [mkCircLegalMove_val, hset]
    rw [circSgValue_eq_of_relabelling_linear (circRelabelling_1XX1 (emptyBoard (l - 4)))]
    exact (thm_main_SG_emptyBoard (l - 4)).1.mpr
      (by rcases hmod with h | h <;> [exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))));
        exact Or.inr (Or.inr (Or.inl (by omega)))])
  exact circSgValue_ne_of_step (m := hm) hzero

private theorem circSgValue_twoX_swap (a b : ℕ) :
    circSgValue ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b) =
      circSgValue ([true] ++ emptyBoard b ++ [true] ++ emptyBoard a) := by
  have hrev : ([true] ++ emptyBoard a ++ [true] ++ emptyBoard b).reverse =
      (emptyBoard b ++ [true] ++ emptyBoard a) ++ [true] := by
    simp [List.append_assoc]
  have hrot := rotate_append_length (emptyBoard b ++ [true] ++ emptyBoard a) [true]
  rw [← circSgValue_reverse, hrev,
    ← circSgValue_rotate _ (emptyBoard b ++ [true] ++ emptyBoard a).length, hrot]
  simp [List.append_assoc]

private theorem chi2_adj_ne_zero (x : ZMod 10) : chi2 x ≠ 0 ∨ chi2 (x + 1) ≠ 0 := by
  fin_cases x <;> decide

private theorem sgValue_singleX_of_sum_mod_ten {a b : ℕ} (hmod : (a + b) % 10 = 0)
    (hne : chi2 (a : ZMod 10) ≠ 0) :
    sgValue (singleX a b) = 0 := by
  have hsum : (a : ZMod 10) + (b : ZMod 10) = 0 := by
    rw [← Nat.cast_add, ← ZMod.natCast_mod, hmod, Nat.cast_zero]
  have hb : (b : ZMod 10) = -(a : ZMod 10) := eq_neg_of_add_eq_zero_right hsum
  have hchi_eq : chi2 (b : ZMod 10) = chi2 (a : ZMod 10) := by
    rw [hb]
    exact (proposition_2_1 (a : ZMod 10) 0).2.2.2.1
  have hprod : chi2 (a : ZMod 10) * chi2 (b : ZMod 10) = 1 := by
    rw [hchi_eq]
    rcases chi2_eq_zero_or_one_or_neg_one (a : ZMod 10) with h | h | h
    · exact absurd h hne
    · simp [h]
    · simp [h]
  have hreg : InRegular 1 (singleX a b) :=
    (inRegular_iff 1 _).mpr (Or.inr (Or.inl ((inR1_iff 1 _).mpr ⟨a, b, rfl, hprod⟩)))
  simpa using thm_main_SG (Or.inl rfl) hreg

private theorem circSgValue_twoX_ne_zero {l d₁ d₂ : ℕ} (hl : l % 10 = 5)
    (hsum : d₁ + d₂ + 2 = l) (hlt : d₁ < d₂) :
    circSgValue ([true] ++ emptyBoard d₁ ++ [true] ++ emptyBoard d₂) ≠ 0 := by
  rcases Nat.lt_trichotomy d₁ 1 with hd0 | rfl | hd2
  · have hd0' : d₁ = 0 := by omega
    subst hd0'
    have hrot : ([false, true, true, false] ++ emptyBoard (l - 4)).rotate 1 =
        [true] ++ emptyBoard 0 ++ [true] ++ emptyBoard d₂ := by
      rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
      simp only [emptyBoard_zero, List.cons_append, List.nil_append, List.append_nil,
        List.cons.injEq, true_and]
      rw [show false :: (emptyBoard (l - 4) ++ [false]) =
          emptyBoard 1 ++ emptyBoard (l - 4) ++ emptyBoard 1 from rfl,
        ← emptyBoard_add, ← emptyBoard_add]
      exact congrArg emptyBoard (by omega)
    rw [← hrot, circSgValue_rotate,
      circSgValue_eq_of_relabelling_linear (circRelabelling_1XX1 (emptyBoard (l - 4)))]
    have hval : sgValue (emptyBoard (l - 4)) = 1 :=
      (thm_main_SG_emptyBoard (l - 4)).2.mpr (Or.inl (by omega))
    omega
  · have hw : [true] ++ emptyBoard 1 ++ [true] ++ emptyBoard d₂ =
        [true, false, true, false, false] ++ emptyBoard (l - 5) := by
      have hd2' : emptyBoard d₂ = [false, false] ++ emptyBoard (l - 5) := by
        rw [← emptyBoard_two, ← emptyBoard_add]
        exact congrArg emptyBoard (by omega)
      simp [hd2', emptyBoard_one]
    rw [hw]
    have hset : ([true, false, true, false, false] ++ emptyBoard (l - 5)).set 3 true =
        [true, false, true, true, false] ++ emptyBoard (l - 5) := rfl
    let hm : CircLegalMove ([true, false, true, false, false] ++ emptyBoard (l - 5)) :=
      mkCircLegalMove 3 (by simp) rfl
        (by rw [hset]; exact not_circHasThreeInARow_X1XX1_emptyBoard (l - 5))
    have hzero : circSgValue
        (([true, false, true, false, false] ++ emptyBoard (l - 5)).set hm.1 true) = 0 := by
      rw [mkCircLegalMove_val, hset,
        circSgValue_eq_of_relabelling_linear (circRelabelling_X1XX1 (emptyBoard (l - 5))),
        ← singleX_zero_right]
      refine sgValue_singleX_of_sum_mod_ten (by omega) ?_
      rw [chi2_natCast_mod, show (l - 5) % 10 = 0 by omega]
      decide
    exact circSgValue_ne_of_step (m := hm) hzero
  · let w : Board := [true] ++ emptyBoard d₁ ++ [true] ++ emptyBoard d₂
    rcases chi2_adj_ne_zero ((d₁ - 2 : ℕ) : ZMod 10) with hchi | hchi
    · have hw_eq : w = true :: false :: (emptyBoard (d₁ - 1) ++ [true] ++ emptyBoard d₂) := by
        have hd1' : emptyBoard d₁ = false :: emptyBoard (d₁ - 1) := emptyBoard_pred_cons (by omega)
        simp [w, hd1']
      have hset : w.set 1 true =
          ([false, true, true, false] ++ singleX (d₁ - 2) (d₂ - 1)).rotate 1 := by
        rw [hw_eq, List.set_cons_succ, List.set_cons_zero, List.cons_append,
          List.rotate_cons_succ, List.rotate_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and]
        have hd1' : emptyBoard (d₁ - 1) = false :: emptyBoard (d₁ - 2) :=
          emptyBoard_pred_cons (by omega)
        have hd2' : emptyBoard d₂ = emptyBoard (d₂ - 1) ++ [false] :=
          emptyBoard_pred_succ (by omega)
        rw [hd1', hd2']
        simp [singleX, List.append_assoc]
      have hvalid : ¬ CircHasThreeInARow (w.set 1 true) := by
        rw [hset, circHasThreeInARow_rotate]
        exact not_circHasThreeInARow_1XX1_singleX (d₁ - 2) (d₂ - 1)
      let hm : CircLegalMove w :=
        mkCircLegalMove 1 (by simp only [w, List.length_append, List.length_cons,
          List.length_nil, emptyBoard_length]; omega) (by simp [hw_eq]) hvalid
      have hzero : circSgValue (w.set hm.1 true) = 0 := by
        rw [mkCircLegalMove_val, hset, circSgValue_rotate,
          circSgValue_eq_of_relabelling_linear
            (circRelabelling_1XX1 (singleX (d₁ - 2) (d₂ - 1)))]
        exact sgValue_singleX_of_sum_mod_ten (by omega) hchi
      exact circSgValue_ne_of_step (m := hm) hzero
    · have hchi' : chi2 ((d₁ - 1 : ℕ) : ZMod 10) ≠ 0 := by
        rw [show d₁ - 1 = (d₁ - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
        exact hchi
      have hw_eq : w =
          ([true] ++ emptyBoard d₁ ++ [true] ++ emptyBoard (d₂ - 1)) ++ [false] := by
        have hd2' : emptyBoard d₂ = emptyBoard (d₂ - 1) ++ [false] :=
          emptyBoard_pred_succ (by omega)
        simp [w, hd2', List.append_assoc]
      have hlen_pre : ([true] ++ emptyBoard d₁ ++ [true] ++ emptyBoard (d₂ - 1)).length =
          l - 1 := by
        simp; omega
      have hset : w.set (l - 1) true =
          ([false, true, true, false] ++ singleX (d₁ - 1) (d₂ - 2)).rotate 2 := by
        rw [hw_eq, List.set_append_right _ _ (by omega), hlen_pre, Nat.sub_self,
          List.set_cons_zero]
        have hrot : ([false, true, true, false] ++ singleX (d₁ - 1) (d₂ - 2)).rotate 2 =
            [true, false] ++ singleX (d₁ - 1) (d₂ - 2) ++ [false, true] := by
          simp [List.append_assoc]
        rw [hrot]
        have hd1' : emptyBoard d₁ = false :: emptyBoard (d₁ - 1) := emptyBoard_pred_cons (by omega)
        have hd2' : emptyBoard (d₂ - 1) = emptyBoard (d₂ - 2) ++ [false] :=
          emptyBoard_pred_succ (by omega)
        rw [hd1', hd2']
        simp [singleX, List.append_assoc]
      have hlen_w : l - 1 < w.length := by
        simp only [w, List.length_append, List.length_cons, List.length_nil, emptyBoard_length]
        omega
      have hf : w[l - 1]'hlen_w = false := by
        have hq : w[l - 1]? = some false := by
          rw [hw_eq, List.getElem?_append_right (by omega), hlen_pre, Nat.sub_self]
          rfl
        rw [List.getElem?_eq_getElem hlen_w, Option.some.injEq] at hq
        exact hq
      have hvalid : ¬ CircHasThreeInARow (w.set (l - 1) true) := by
        rw [hset, circHasThreeInARow_rotate]
        exact not_circHasThreeInARow_1XX1_singleX (d₁ - 1) (d₂ - 2)
      let hm : CircLegalMove w :=
        mkCircLegalMove (l - 1) hlen_w hf hvalid
      have hzero : circSgValue (w.set hm.1 true) = 0 := by
        rw [mkCircLegalMove_val, hset, circSgValue_rotate,
          circSgValue_eq_of_relabelling_linear
            (circRelabelling_1XX1 (singleX (d₁ - 1) (d₂ - 2)))]
        exact sgValue_singleX_of_sum_mod_ten (by omega) hchi'
      exact circSgValue_ne_of_step (m := hm) hzero

private theorem circSgValue_true_emptyBoard_mod_five {l : ℕ} (hl : l % 10 = 5) :
    circSgValue (true :: emptyBoard (l - 1)) = 0 := by
  apply circSgValue_eq_zero_of_forall_step
  intro q
  have hq_pos : 1 ≤ q.1.1 := by
    by_contra hlt
    have h0 : q.1.1 = 0 := by omega
    have hf : (true :: emptyBoard (l - 1))[0] = false := by simpa [h0] using q.2.1
    cases hf
  have hq_lt : q.1.1 < l := by
    have h := q.1.2
    simp only [List.length_cons, emptyBoard_length] at h
    omega
  let d₁ := q.1.1 - 1
  let d₂ := l - 2 - d₁
  have hsum : d₁ + d₂ + 2 = l := by omega
  have hset : (true :: emptyBoard (l - 1)).set q.1 true =
      [true] ++ emptyBoard d₁ ++ [true] ++ emptyBoard d₂ := by
    have hq_eq : q.1.1 = d₁ + 1 := by omega
    change (true :: emptyBoard (l - 1)).set q.1.1 true = _
    rw [hq_eq, List.set_cons_succ, set_emptyBoard (by omega)]
    have hd2 : l - 1 - 1 - d₁ = d₂ := by omega
    rw [hd2, singleX_def]
    simp [List.append_assoc]
  rw [hset]
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · exact circSgValue_twoX_ne_zero hl hsum hlt
  · omega
  · rw [circSgValue_twoX_swap]
    exact circSgValue_twoX_ne_zero hl (by omega) hgt

private theorem circSgValue_emptyBoard_mod_five {l : ℕ} (hl : l % 10 = 5) :
    circSgValue (emptyBoard l) = 1 := by
  have hl5 : 5 ≤ l := by omega
  have hzero : circSgValue (true :: emptyBoard (l - 1)) = 0 :=
    circSgValue_true_emptyBoard_mod_five hl
  have hset0 : (emptyBoard l).set 0 true = true :: emptyBoard (l - 1) := by
    rw [emptyBoard_pred_cons (by omega), List.set_cons_zero]
  let hm0 : CircLegalMove (emptyBoard l) :=
    mkCircLegalMove 0 (by simp; omega)
      (by simp [emptyBoard])
      (by rw [hset0]; exact not_circHasThreeInARow_true_emptyBoard (l - 1))
  refine circSgValue_eq_one_of_steps (fun p ↦ ?_) ⟨hm0, ?_⟩
  · rw [circSgValue_set_emptyBoard p, hzero]
    decide
  · rw [mkCircLegalMove_val, hset0, hzero]

/-- **Circular Chessboards Proposition**: on an empty circular board of length `l`,
`circSgValue (emptyBoard l) = 0` for `l % 10 ∈ {0, 2, 3, 4, 6, 7, 8}` and
`circSgValue (emptyBoard l) = 1` for `l % 10 = 5`. -/
theorem circular_chessboards_proposition (l : ℕ) :
    (l % 10 = 0 ∨ l % 10 = 2 ∨ l % 10 = 3 ∨ l % 10 = 4 ∨ l % 10 = 6 ∨ l % 10 = 7 ∨
      l % 10 = 8 → circSgValue (emptyBoard l) = 0) ∧
    (l % 10 = 5 → circSgValue (emptyBoard l) = 1) := by
  refine ⟨fun h ↦ ?_, circSgValue_emptyBoard_mod_five⟩
  rcases h with h | h | h | h | h | h | h
  · exact circSgValue_emptyBoard_even (Nat.even_iff.mpr (by omega))
  · exact circSgValue_emptyBoard_even (Nat.even_iff.mpr (by omega))
  · by_cases hl7 : 7 ≤ l
    · exact circSgValue_emptyBoard_mod_three_seven hl7 (Or.inl h)
    · have hl3 : l = 3 := by omega
      subst hl3
      exact circSgValue_emptyBoard_three
  · exact circSgValue_emptyBoard_even (Nat.even_iff.mpr (by omega))
  · exact circSgValue_emptyBoard_even (Nat.even_iff.mpr (by omega))
  · exact circSgValue_emptyBoard_mod_three_seven (by omega) (Or.inr h)
  · exact circSgValue_emptyBoard_even (Nat.even_iff.mpr (by omega))

end Papers.arxiv_2604_16759
