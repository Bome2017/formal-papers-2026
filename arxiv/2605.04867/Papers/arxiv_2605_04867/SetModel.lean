module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, "First server's effect on
   the expected number of games in tennis", arXiv:2605.04867, https://arxiv.org/abs/2605.04867.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2605_04867.Defs

import Mathlib.Tactic.Positivity

/-!
# Set-Level Tennis Probability Model and Serve-Order Invariance (`arXiv:2605.04867`)

This module formalizes the 12-point tiebreak dynamic program and Newton-Keller server-order
invariance, the Appendix A.1-A.6 set-score polynomials, the 12-game Markov chain score-reaching
dynamic program, the induced `PMF SetScore` distribution via `ProbabilityTheory.IsProbDist.toPMF`,
the Newton-Keller identities and set-win probability invariance, and the alternating service-game
counting formulas over the finite carriers in `Papers.arxiv_2605_04867.Defs`.

Notation remarks for `main_2.tex`:
- Throughout `\eqref{NK18}`, `\eqref{NK23}`, and the set-level derivations, the first subscript
  `n` in `\mathcal{S}_{nm}^{\sigma}` denotes the games won by the initial server `\sigma` (as
  stated in Section 1, line 92), matching the `firstGames`/`secondGames` convention in `SetScore`
  rather than always indexing from `A`'s perspective (lines 623-626).
- In `\eqref{NK23}` (line 99), the final term `$S_{46}^{B}$` is printed in roman font for
  `$\mathcal{S}_{46}^{B}$`.
- In Appendix lines 628 and 636, `$S_{06}$` and `$S_{mn}$` denote `$S_{60}$` and `$S_{nm}$`
  evaluated at the swapped hold/break arguments
  `(1 - \mathcal{G}_A, \mathcal{G}_A, 1 - \mathcal{G}_B, \mathcal{G}_B)`.

## Main declarations

- `Papers.arxiv_2605_04867.deuceTiebreakProb`,
  `Papers.arxiv_2605_04867.tsum_deuceTiebreakBlock`,
  `Papers.arxiv_2605_04867.tbSchedA`, `Papers.arxiv_2605_04867.tbSchedA_def`,
  `Papers.arxiv_2605_04867.tbWinFrom`, `Papers.arxiv_2605_04867.tbWinFrom_def`,
  `Papers.arxiv_2605_04867.tbWinFrom_nil`, `Papers.arxiv_2605_04867.tbWinFrom_cons`,
  `Papers.arxiv_2605_04867.tiebreakWinProb`,
  `Papers.arxiv_2605_04867.tiebreakWinProb_A_eq_B`: point-by-point 12-point tiebreak dynamic
  program, geometric-series absorption from `6-6`, and permutation-based server-order invariance.
- `Papers.arxiv_2605_04867.polyS60`, `Papers.arxiv_2605_04867.polyS61`,
  `Papers.arxiv_2605_04867.polyS62`, `Papers.arxiv_2605_04867.polyS63`,
  `Papers.arxiv_2605_04867.polyS64`, `Papers.arxiv_2605_04867.polyS75`,
  `Papers.arxiv_2605_04867.setScoreBaseProb`, `Papers.arxiv_2605_04867.setReachSixSix`,
  `Papers.arxiv_2605_04867.setReachDP`, `Papers.arxiv_2605_04867.setReachDP_def`,
  `Papers.arxiv_2605_04867.setReachDP_zero_zero`, `Papers.arxiv_2605_04867.setReachDP_succ_zero`,
  `Papers.arxiv_2605_04867.setReachDP_zero_succ`, `Papers.arxiv_2605_04867.setReachDP_succ_succ`,
  `Papers.arxiv_2605_04867.setReachDP_eq_baseProb`, `Papers.arxiv_2605_04867.setReachDP_6_6_eq`,
  `Papers.arxiv_2605_04867.setScoreDistOfProbs`,
  `Papers.arxiv_2605_04867.setScorePMFOfProbs`: Appendix A.1-A.6 polynomials, 12-game Markov
  chain verification, and genuine `PMF SetScore` law.
- `Papers.arxiv_2605_04867.setScoreDistOfProbs_A_s60`,
  `Papers.arxiv_2605_04867.setScoreDistOfProbs_A_s75`,
  `Papers.arxiv_2605_04867.setScoreDistOfProbs_A_s76`,
  `Papers.arxiv_2605_04867.setScoreDistOfProbs_A_s61_add_s62`,
  `Papers.arxiv_2605_04867.setScoreDistOfProbs_A_s63_add_s64`,
  `Papers.arxiv_2605_04867.setWinProbOfProbs`,
  `Papers.arxiv_2605_04867.setWinProbOfProbs_eq_measure`,
  `Papers.arxiv_2605_04867.setWinProbOfProbs_A_eq_B`,
  `Papers.arxiv_2605_04867.setWinProbOfProbs_mem_Ioo`: Newton-Keller identities, measure bridge,
  and server-order invariance of the set-win probability.
- `Papers.arxiv_2605_04867.serveAt`, `Papers.arxiv_2605_04867.card_serveAt_fst`,
  `Papers.arxiv_2605_04867.card_serveAt_snd`: alternating service-game counts
  `\lceil n/2 \rceil` and `\lfloor n/2 \rfloor`.

## Source correspondence

Source file: `main_2.tex`:
- Section 1 (`\eqref{NK18}`, `\eqref{NK23}`, lines 92-100):
  `setScoreDistOfProbs_A_s60`, `setScoreDistOfProbs_A_s75`, `setScoreDistOfProbs_A_s76`,
  `setScoreDistOfProbs_A_s06`, `setScoreDistOfProbs_A_s57`, `setScoreDistOfProbs_A_s67`,
  `setScoreDistOfProbs_A_s61_add_s62`, `setScoreDistOfProbs_A_s63_add_s64`,
  `setScoreDistOfProbs_A_s16_add_s26`, `setScoreDistOfProbs_A_s36_add_s46`,
  `setWinProbOfProbs_A_eq_B`.
- Section 4.4 (lines 509-513): `serveAt`, `card_serveAt_fst`, `card_serveAt_snd`.
- Appendix (lines 623-656) and cited Newton-Keller equations (A.1)-(A.6) and §3.2-§3.3:
  `deuceTiebreakProb`, `tsum_deuceTiebreakBlock`, `tbWinFrom`, `tiebreakWinProb`,
  `tiebreakWinProb_A_eq_B`, `polyS60`-`polyS75`, `setScoreBaseProb`, `setReachSixSix`,
  `setReachDP`, `setReachDP_eq_baseProb`, `setReachDP_6_6_eq`, `setScoreDistOfProbs`,
  `setScorePMFOfProbs`.

-/

@[expose] public section

open scoped BigOperators ENNReal
open ProbabilityTheory

namespace Papers.arxiv_2605_04867

section TiebreakModel

/-- Probability that the first player wins a tiebreak from `6-6` (or any subsequent two-point
deuce block), given point-on-serve win probabilities `pa` and `pb`. -/
noncomputable def deuceTiebreakProb (pa pb : ℝ) : ℝ :=
  (pa * (1 - pb)) / (pa * (1 - pb) + (1 - pa) * pb)

/-- Unfolding formula for `Papers.arxiv_2605_04867.deuceTiebreakProb`. -/
lemma deuceTiebreakProb_def (pa pb : ℝ) :
    deuceTiebreakProb pa pb = (pa * (1 - pb)) / (pa * (1 - pb) + (1 - pa) * pb) := rfl

/-- Geometric-series absorption of two-point deuce tiebreak blocks starting from `6-6`. -/
theorem tsum_deuceTiebreakBlock {pa pb : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1)
    (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1) (hpos : 0 < pa * (1 - pb) + (1 - pa) * pb) :
    let w := pa * (1 - pb)
    let s := 1 - (w + (1 - pa) * pb)
    0 ≤ s ∧ s < 1 ∧ ∑' n : ℕ, s ^ n * w = deuceTiebreakProb pa pb := by
  dsimp only
  have hs_eq : 1 - (pa * (1 - pb) + (1 - pa) * pb) = pa * pb + (1 - pa) * (1 - pb) := by ring
  have hs0 : 0 ≤ 1 - (pa * (1 - pb) + (1 - pa) * pb) := by
    rw [hs_eq]
    have h1 : 0 ≤ 1 - pa := sub_nonneg.mpr hpa1
    have h2 : 0 ≤ 1 - pb := sub_nonneg.mpr hpb1
    positivity
  have hs1 : 1 - (pa * (1 - pb) + (1 - pa) * pb) < 1 := by linarith
  refine ⟨hs0, hs1, ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one hs0 hs1, deuceTiebreakProb]
  have hsub : 1 - (1 - (pa * (1 - pb) + (1 - pa) * pb)) = pa * (1 - pb) + (1 - pa) * pb := by ring
  rw [hsub, inv_mul_eq_div]

/-- Complementarity of `deuceTiebreakProb` under swapping server probabilities. -/
lemma deuceTiebreakProb_add_swap {pa pb : ℝ} (hne : pa * (1 - pb) + (1 - pa) * pb ≠ 0) :
    deuceTiebreakProb pa pb + deuceTiebreakProb pb pa = 1 := by
  have hden : pb * (1 - pa) + (1 - pb) * pa = pa * (1 - pb) + (1 - pa) * pb := by ring
  rw [deuceTiebreakProb, deuceTiebreakProb, hden, ← add_div, div_eq_one_iff_eq hne]; ring

/-- For point probabilities in `[0, 1]`, `deuceTiebreakProb pa pb` lies in `[0, 1]`. -/
lemma deuceTiebreakProb_mem_Icc {pa pb : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1)
    (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1) : deuceTiebreakProb pa pb ∈ Set.Icc 0 1 := by
  rw [deuceTiebreakProb]
  have h1 : 0 ≤ pa * (1 - pb) := mul_nonneg hpa0 (sub_nonneg.mpr hpb1)
  have h2 : 0 ≤ (1 - pa) * pb := mul_nonneg (sub_nonneg.mpr hpa1) hpb0
  have hd : 0 ≤ pa * (1 - pb) + (1 - pa) * pb := add_nonneg h1 h2
  refine ⟨div_nonneg h1 hd, ?_⟩
  rcases eq_or_lt_of_le hd with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]; linarith

/-- For point probabilities in `(0, 1)`, `deuceTiebreakProb pa pb` lies in `(0, 1)`. -/
lemma deuceTiebreakProb_mem_Ioo {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) : deuceTiebreakProb pa pb ∈ Set.Ioo 0 1 := by
  rw [deuceTiebreakProb]
  have h1 : 0 < pa * (1 - pb) := mul_pos hpa.1 (sub_pos.mpr hpb.2)
  have h2 : 0 < (1 - pa) * pb := mul_pos (sub_pos.mpr hpa.2) hpb.1
  have hd : 0 < pa * (1 - pb) + (1 - pa) * pb := add_pos h1 h2
  refine ⟨div_pos h1 hd, ?_⟩
  rw [div_lt_one hd]; linarith

/-- Alternating serve schedule for the first 12 points of a tiebreak initiated by player `A`. -/
def tbSchedA : List Bool :=
  [true, false, false, true, true, false, false, true, true, false, false, true]

/-- Unfolding formula for `Papers.arxiv_2605_04867.tbSchedA`. -/
lemma tbSchedA_def :
    tbSchedA =
      [true, false, false, true, true, false, false, true, true, false, false, true] := rfl

/-- The pre-deuce tiebreak serve schedule `tbSchedA` has length `12`. -/
lemma tbSchedA_length : tbSchedA.length = 12 := rfl

/-- Negating the boolean server flags in `tbSchedA` yields a permutation of `tbSchedA`. -/
lemma tbSchedA_perm_map_not : tbSchedA.Perm (tbSchedA.map Bool.not) := by
  rw [List.perm_iff_count]; intro b; cases b <;> decide

/-- Dynamic-programming win probability for the first player in a 12-point tiebreak from
score `(a, b)` along remaining serve schedule `l`, with `6-6` continuation probability `d`. -/
def tbWinFrom (pa pb d : ℝ) : List Bool → ℕ → ℕ → ℝ
  | [], a, _ => if 7 ≤ a then 1 else if a = 6 then d else 0
  | s :: rest, a, b =>
      if 7 ≤ a then 1
      else if 7 ≤ b then 0
      else
        let p := if s then pa else 1 - pb
        p * tbWinFrom pa pb d rest (a + 1) b + (1 - p) * tbWinFrom pa pb d rest a (b + 1)

/-- Unfolding formula for `Papers.arxiv_2605_04867.tbWinFrom`. -/
lemma tbWinFrom_def (pa pb d : ℝ) (l : List Bool) (a b : ℕ) :
    tbWinFrom pa pb d l a b = match l with
      | [] => if 7 ≤ a then 1 else if a = 6 then d else 0
      | s :: rest =>
          if 7 ≤ a then 1
          else if 7 ≤ b then 0
          else
            let p := if s then pa else 1 - pb
            p * tbWinFrom pa pb d rest (a + 1) b +
              (1 - p) * tbWinFrom pa pb d rest a (b + 1) := by
  cases l <;> rfl

@[simp, grind =] lemma tbWinFrom_nil (pa pb d : ℝ) (a b : ℕ) :
    tbWinFrom pa pb d [] a b = if 7 ≤ a then 1 else if a = 6 then d else 0 := rfl

@[simp, grind =] lemma tbWinFrom_cons (pa pb d : ℝ) (s : Bool) (rest : List Bool) (a b : ℕ) :
    tbWinFrom pa pb d (s :: rest) a b =
      if 7 ≤ a then 1
      else if 7 ≤ b then 0
      else
        let p := if s then pa else 1 - pb
        p * tbWinFrom pa pb d rest (a + 1) b +
          (1 - p) * tbWinFrom pa pb d rest a (b + 1) := rfl

private def suffixConv (pa pb : ℝ) : List Bool → (ℕ → ℝ) → ℕ → ℝ
  | [], f, a => f a
  | s :: rest, f, a =>
      let p := if s then pa else 1 - pb
      p * suffixConv pa pb rest f (a + 1) + (1 - p) * suffixConv pa pb rest f a

private lemma suffixConv_perm (pa pb : ℝ) {l₁ l₂ : List Bool} (h : l₁.Perm l₂) :
    ∀ (f : ℕ → ℝ) (a : ℕ), suffixConv pa pb l₁ f a = suffixConv pa pb l₂ f a := by
  induction h with
  | nil => intro f a; rfl
  | cons x _ ih => intro f a; simp only [suffixConv, ih f (a + 1), ih f a]
  | swap x y l => intro f a; simp only [suffixConv]; ring
  | trans _ _ ih₁ ih₂ => intro f a; exact (ih₁ f a).trans (ih₂ f a)

private lemma suffixConv_eq_one_of_ge (pa pb : ℝ) (f : ℕ → ℝ) (hf : ∀ k, 7 ≤ k → f k = 1) :
    ∀ (l : List Bool) (a : ℕ), 7 ≤ a → suffixConv pa pb l f a = 1 := by
  intro l; induction l with
  | nil => intro a ha; exact hf a ha
  | cons s rest ih => intro a ha; simp only [suffixConv, ih (a + 1) (by omega), ih a ha]; ring

private lemma suffixConv_eq_zero_of_le (pa pb : ℝ) (f : ℕ → ℝ) :
    ∀ (l : List Bool) (a : ℕ), (∀ k ≤ a + l.length, f k = 0) →
      suffixConv pa pb l f a = 0 := by
  intro l; induction l with
  | nil => intro a ha; exact ha a (by simp)
  | cons s rest ih =>
    intro a ha; simp only [suffixConv]
    rw [ih (a + 1) (fun k hk ↦ ha k (by simp at hk ⊢; omega)),
      ih a (fun k hk ↦ ha k (by simp at hk ⊢; omega))]; ring

private lemma tbWinFrom_eq_suffixConv (pa pb d : ℝ) :
    ∀ (l : List Bool) (a b : ℕ), a + b + l.length = 12 →
      tbWinFrom pa pb d l a b =
        suffixConv pa pb l (fun k ↦ if 7 ≤ k then 1 else if k = 6 then d else 0) a := by
  intro l; induction l with
  | nil => intro a b _; rfl
  | cons s rest ih =>
    intro a b hab; rw [tbWinFrom]
    by_cases ha : 7 ≤ a
    · simp only [ha, ↓reduceIte]; symm
      exact suffixConv_eq_one_of_ge pa pb _ (fun k hk ↦ by simp [hk]) (s :: rest) a ha
    · by_cases hb : 7 ≤ b
      · simp only [ha, hb, ↓reduceIte]; symm
        refine suffixConv_eq_zero_of_le pa pb _ (s :: rest) a fun k hk ↦ ?_
        simp only [List.length_cons] at hab hk
        have hk7 : ¬ 7 ≤ k := by omega
        have hk6 : k ≠ 6 := by omega
        simp [hk7, hk6]
      · simp only [ha, hb, ↓reduceIte, suffixConv]
        rw [ih (a + 1) b (by simp at hab ⊢; omega), ih a (b + 1) (by simp at hab ⊢; omega)]

private lemma tbWinFrom_add_map_not (pa pb dA dB : ℝ) (hd : dA + dB = 1) :
    ∀ (l : List Bool) (a b : ℕ), a + b + l.length = 12 →
      tbWinFrom pa pb dA l a b + tbWinFrom pb pa dB (l.map Bool.not) b a = 1 := by
  intro l; induction l with
  | nil =>
    intro a b hab
    simp only [List.map_nil, tbWinFrom, List.length_nil, add_zero] at hab ⊢
    by_cases ha : 7 ≤ a
    · have hb7 : ¬ 7 ≤ b := by omega
      have hb6 : b ≠ 6 := by omega
      simp [ha, hb7, hb6]
    · by_cases hb : 7 ≤ b
      · have ha6 : a ≠ 6 := by omega
        simp [ha, hb, ha6]
      · have ha6 : a = 6 := by omega
        have hb6 : b = 6 := by omega
        simp [ha6, hb6, hd]
  | cons s rest ih =>
    intro a b hab; simp only [List.map_cons, tbWinFrom]
    by_cases ha : 7 ≤ a
    · have hb7 : ¬ 7 ≤ b := by simp at hab; omega
      simp [ha, hb7]
    · by_cases hb : 7 ≤ b
      · simp [ha, hb]
      · simp only [ha, hb, ↓reduceIte]
        have ih1 := ih (a + 1) b (by simp at hab ⊢; omega)
        have ih2 := ih a (b + 1) (by simp at hab ⊢; omega)
        have h1 : tbWinFrom pb pa dB (List.map not rest) b (a + 1) =
            1 - tbWinFrom pa pb dA rest (a + 1) b := by linarith
        have h2 : tbWinFrom pb pa dB (List.map not rest) (b + 1) a =
            1 - tbWinFrom pa pb dA rest a (b + 1) := by linarith
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
          rw [h1, h2] <;> ring

/-- Probability that player `A` wins a 12-point tiebreak initiated by server `σ`, given
point-on-serve win probabilities `pa` and `pb`. -/
noncomputable def tiebreakWinProb (σ : Server) (pa pb : ℝ) : ℝ :=
  match σ with
  | .A => tbWinFrom pa pb (deuceTiebreakProb pa pb) tbSchedA 0 0
  | .B => 1 - tbWinFrom pb pa (deuceTiebreakProb pb pa) tbSchedA 0 0

/-- Unfolding formula for `Papers.arxiv_2605_04867.tiebreakWinProb`. -/
lemma tiebreakWinProb_def (σ : Server) (pa pb : ℝ) :
    tiebreakWinProb σ pa pb =
      match σ with
      | .A => tbWinFrom pa pb (deuceTiebreakProb pa pb) tbSchedA 0 0
      | .B => 1 - tbWinFrom pb pa (deuceTiebreakProb pb pa) tbSchedA 0 0 := rfl

@[simp, grind =] lemma tiebreakWinProb_A (pa pb : ℝ) :
    tiebreakWinProb .A pa pb = tbWinFrom pa pb (deuceTiebreakProb pa pb) tbSchedA 0 0 := rfl
@[simp, grind =] lemma tiebreakWinProb_B (pa pb : ℝ) :
    tiebreakWinProb .B pa pb = 1 - tbWinFrom pb pa (deuceTiebreakProb pb pa) tbSchedA 0 0 := rfl

/-- Newton-Keller tiebreak server-order invariance: the probability that player `A` wins a
tiebreak is independent of which player serves first. -/
theorem tiebreakWinProb_A_eq_B {pa pb : ℝ} (hne : pa * (1 - pb) + (1 - pa) * pb ≠ 0) :
    tiebreakWinProb .A pa pb = tiebreakWinProb .B pa pb := by
  rw [tiebreakWinProb_A, tiebreakWinProb_B]
  have hsum := tbWinFrom_add_map_not pa pb (deuceTiebreakProb pa pb) (deuceTiebreakProb pb pa)
    (deuceTiebreakProb_add_swap hne) tbSchedA 0 0 (by simp [tbSchedA_length])
  have hperm : tbWinFrom pb pa (deuceTiebreakProb pb pa) (tbSchedA.map Bool.not) 0 0 =
      tbWinFrom pb pa (deuceTiebreakProb pb pa) tbSchedA 0 0 := by
    rw [tbWinFrom_eq_suffixConv pb pa _ (tbSchedA.map Bool.not) 0 0 (by simp [tbSchedA_length]),
      tbWinFrom_eq_suffixConv pb pa _ tbSchedA 0 0 (by simp [tbSchedA_length])]
    exact suffixConv_perm pb pa tbSchedA_perm_map_not.symm _ 0
  linarith

private lemma tbWinFrom_mem_Icc {pa pb d : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1)
    (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1) (hd : d ∈ Set.Icc 0 1) :
    ∀ (l : List Bool) (a b : ℕ), tbWinFrom pa pb d l a b ∈ Set.Icc 0 1 := by
  intro l; induction l with
  | nil =>
    intro a b; rw [tbWinFrom]
    split_ifs <;> first | exact ⟨zero_le_one, le_rfl⟩ | exact hd | exact ⟨le_rfl, zero_le_one⟩
  | cons s rest ih =>
    intro a b; rw [tbWinFrom]; dsimp only; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · have hx := ih (a + 1) b; have hy := ih a (b + 1)
      have hp1 : 0 ≤ 1 - pb := sub_nonneg.mpr hpb1
      have hp2 : 1 - pb ≤ 1 := sub_le_self 1 hpb0
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    · have hx := ih (a + 1) b; have hy := ih a (b + 1)
      have hp1 : 0 ≤ 1 - pb := sub_nonneg.mpr hpb1
      have hp2 : 1 - pb ≤ 1 := sub_le_self 1 hpb0
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

private lemma tbWinFrom_mem_Ioo {pa pb d : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hd : d ∈ Set.Ioo 0 1) :
    ∀ (l : List Bool) (a b : ℕ), a < 7 → b < 7 → a + b + l.length = 12 →
      tbWinFrom pa pb d l a b ∈ Set.Ioo 0 1 := by
  intro l; induction l with
  | nil =>
    intro a b ha hb hab; simp only [List.length_nil, add_zero] at hab
    have ha6 : a = 6 := by omega
    simp only [tbWinFrom, ↓reduceIte, ha6]; exact hd
  | cons s rest ih =>
    intro a b ha hb hab
    have ha7 : ¬ 7 ≤ a := by omega
    have hb7 : ¬ 7 ≤ b := by omega
    simp only [tbWinFrom, ha7, hb7, ↓reduceIte]
    have hp : (if s then pa else 1 - pb) ∈ Set.Ioo 0 1 := by
      cases s
      · exact ⟨sub_pos.mpr hpb.2, sub_lt_self 1 hpb.1⟩
      · exact hpa
    have hy_icc := tbWinFrom_mem_Icc hpa.1.le hpa.2.le hpb.1.le hpb.2.le
      ⟨hd.1.le, hd.2.le⟩ rest a (b + 1)
    have hlen : (s :: rest).length = rest.length + 1 := rfl
    rw [hlen] at hab
    by_cases ha6 : a = 6
    · have hy_ioo := ih a (b + 1) ha (by omega) (by omega)
      have hx_eq : tbWinFrom pa pb d rest (a + 1) b = 1 := by cases rest <;> simp [tbWinFrom, ha6]
      rw [hx_eq]; exact ⟨by nlinarith [hp.1, hp.2, hy_ioo.1], by nlinarith [hp.1, hp.2, hy_ioo.2]⟩
    · have hx_ioo := ih (a + 1) b (by omega) hb (by omega)
      refine ⟨by nlinarith [hp.1, hp.2, hx_ioo.1, hy_icc.1], ?_⟩
      by_cases hb6 : b = 6
      · have hy_eq : tbWinFrom pa pb d rest a (b + 1) = 0 := by
          cases rest with
          | nil =>
            simp only [List.length_nil] at hab
            have ha5 : a = 5 := by omega
            simp [tbWinFrom, ha5]
          | cons s' rest' => simp [tbWinFrom, ha7, hb6]
        rw [hy_eq]; nlinarith [hp.1, hp.2, hx_ioo.2]
      · have hy_ioo := ih a (b + 1) ha (by omega) (by omega)
        nlinarith [hp.1, hp.2, hx_ioo.2, hy_ioo.2]

/-- For point probabilities in `[0, 1]`, `tiebreakWinProb σ pa pb` lies in `[0, 1]`. -/
lemma tiebreakWinProb_mem_Icc (σ : Server) {pa pb : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1)
    (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1) : tiebreakWinProb σ pa pb ∈ Set.Icc 0 1 := by
  cases σ
  · rw [tiebreakWinProb_A]
    exact tbWinFrom_mem_Icc hpa0 hpa1 hpb0 hpb1
      (deuceTiebreakProb_mem_Icc hpa0 hpa1 hpb0 hpb1) tbSchedA 0 0
  · rw [tiebreakWinProb_B]
    have hmem := tbWinFrom_mem_Icc hpb0 hpb1 hpa0 hpa1
      (deuceTiebreakProb_mem_Icc hpb0 hpb1 hpa0 hpa1) tbSchedA 0 0
    exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩

/-- For point probabilities in `(0, 1)`, `tiebreakWinProb σ pa pb` lies in `(0, 1)`. -/
lemma tiebreakWinProb_mem_Ioo (σ : Server) {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) : tiebreakWinProb σ pa pb ∈ Set.Ioo 0 1 := by
  cases σ
  · rw [tiebreakWinProb_A]
    exact tbWinFrom_mem_Ioo hpa hpb (deuceTiebreakProb_mem_Ioo hpa hpb) tbSchedA 0 0
      (by omega) (by omega) (by simp [tbSchedA_length])
  · rw [tiebreakWinProb_B]
    have hmem := tbWinFrom_mem_Ioo hpb hpa (deuceTiebreakProb_mem_Ioo hpb hpa) tbSchedA 0 0
      (by omega) (by omega) (by simp [tbSchedA_length])
    exact ⟨sub_pos.mpr hmem.2, sub_lt_self 1 hmem.1⟩

end TiebreakModel

section SetMarkovAndDist

/-- Newton-Keller polynomial `S_{60}(x₁, y₂)` for a `6-0` set score. -/
def polyS60 (x₁ y₂ : ℝ) : ℝ := (x₁ * y₂) ^ 3

/-- Unfolding formula for `Papers.arxiv_2605_04867.polyS60`. -/
lemma polyS60_def (x₁ y₂ : ℝ) : polyS60 x₁ y₂ = (x₁ * y₂) ^ 3 := rfl

/-- Newton-Keller polynomial `S_{61}(x₁, x₂, y₁, y₂)` for a `6-1` set score. -/
def polyS61 (x₁ x₂ y₁ y₂ : ℝ) : ℝ := 3 * x₁ ^ 3 * x₂ * y₂ ^ 3 + 3 * x₁ ^ 4 * y₁ * y₂ ^ 2

/-- Unfolding formula for `Papers.arxiv_2605_04867.polyS61`. -/
lemma polyS61_def (x₁ x₂ y₁ y₂ : ℝ) :
    polyS61 x₁ x₂ y₁ y₂ = 3 * x₁ ^ 3 * x₂ * y₂ ^ 3 + 3 * x₁ ^ 4 * y₁ * y₂ ^ 2 := rfl

/-- Newton-Keller polynomial `S_{62}(x₁, x₂, y₁, y₂)` for a `6-2` set score. -/
def polyS62 (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  12 * x₁ ^ 3 * x₂ * y₁ * y₂ ^ 3 + 6 * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 + 3 * x₁ ^ 4 * y₁ ^ 2 * y₂ ^ 2

/-- Unfolding formula for `Papers.arxiv_2605_04867.polyS62`. -/
lemma polyS62_def (x₁ x₂ y₁ y₂ : ℝ) :
    polyS62 x₁ x₂ y₁ y₂ = 12 * x₁ ^ 3 * x₂ * y₁ * y₂ ^ 3 + 6 * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 +
      3 * x₁ ^ 4 * y₁ ^ 2 * y₂ ^ 2 := rfl

/-- Newton-Keller polynomial `S_{63}(x₁, x₂, y₁, y₂)` for a `6-3` set score. -/
def polyS63 (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  24 * x₁ ^ 3 * x₂ ^ 2 * y₁ * y₂ ^ 3 + 24 * x₁ ^ 4 * x₂ * y₁ ^ 2 * y₂ ^ 2 +
    4 * x₁ ^ 2 * x₂ ^ 3 * y₂ ^ 4 + 4 * x₁ ^ 5 * y₁ ^ 3 * y₂

/-- Unfolding formula for `Papers.arxiv_2605_04867.polyS63`. -/
lemma polyS63_def (x₁ x₂ y₁ y₂ : ℝ) :
    polyS63 x₁ x₂ y₁ y₂ = 24 * x₁ ^ 3 * x₂ ^ 2 * y₁ * y₂ ^ 3 + 24 * x₁ ^ 4 * x₂ * y₁ ^ 2 * y₂ ^ 2 +
      4 * x₁ ^ 2 * x₂ ^ 3 * y₂ ^ 4 + 4 * x₁ ^ 5 * y₁ ^ 3 * y₂ := rfl

/-- Newton-Keller polynomial `S_{64}(x₁, x₂, y₁, y₂)` for a `6-4` set score. -/
def polyS64 (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  60 * x₁ ^ 3 * x₂ ^ 2 * y₁ ^ 2 * y₂ ^ 3 + 40 * x₁ ^ 2 * x₂ ^ 3 * y₁ * y₂ ^ 4 +
    20 * x₁ ^ 4 * x₂ * y₁ ^ 3 * y₂ ^ 2 + 5 * x₁ * x₂ ^ 4 * y₂ ^ 5 + x₁ ^ 5 * y₁ ^ 4 * y₂

/-- Unfolding formula for `Papers.arxiv_2605_04867.polyS64`. -/
lemma polyS64_def (x₁ x₂ y₁ y₂ : ℝ) :
    polyS64 x₁ x₂ y₁ y₂ = 60 * x₁ ^ 3 * x₂ ^ 2 * y₁ ^ 2 * y₂ ^ 3 +
      40 * x₁ ^ 2 * x₂ ^ 3 * y₁ * y₂ ^ 4 + 20 * x₁ ^ 4 * x₂ * y₁ ^ 3 * y₂ ^ 2 +
      5 * x₁ * x₂ ^ 4 * y₂ ^ 5 + x₁ ^ 5 * y₁ ^ 4 * y₂ := rfl

/-- Newton-Keller polynomial `S_{75}(x₁, x₂, y₁, y₂)` for a `7-5` set score. -/
def polyS75 (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  100 * x₁ ^ 3 * x₂ ^ 3 * y₁ ^ 2 * y₂ ^ 4 + 100 * x₁ ^ 4 * x₂ ^ 2 * y₁ ^ 3 * y₂ ^ 3 +
    25 * x₁ ^ 2 * x₂ ^ 4 * y₁ * y₂ ^ 5 + 25 * x₁ ^ 5 * x₂ * y₁ ^ 4 * y₂ ^ 2 +
    x₁ * x₂ ^ 5 * y₂ ^ 6 + x₁ ^ 6 * y₁ ^ 5 * y₂

/-- Unfolding formula for `Papers.arxiv_2605_04867.polyS75`. -/
lemma polyS75_def (x₁ x₂ y₁ y₂ : ℝ) :
    polyS75 x₁ x₂ y₁ y₂ = 100 * x₁ ^ 3 * x₂ ^ 3 * y₁ ^ 2 * y₂ ^ 4 +
      100 * x₁ ^ 4 * x₂ ^ 2 * y₁ ^ 3 * y₂ ^ 3 + 25 * x₁ ^ 2 * x₂ ^ 4 * y₁ * y₂ ^ 5 +
      25 * x₁ ^ 5 * x₂ * y₁ ^ 4 * y₂ ^ 2 + x₁ * x₂ ^ 5 * y₂ ^ 6 + x₁ ^ 6 * y₁ ^ 5 * y₂ := rfl

/-- Probability of ending in a non-tiebreak terminal set score when the initial server holds with
probability `g₁` and the initial receiver holds with probability `g₂` (`0` on `s76` and `s67`). -/
def setScoreBaseProb (g₁ g₂ : ℝ) : SetScore → ℝ
  | .s60 => polyS60 g₁ (1 - g₂)
  | .s61 => polyS61 g₁ (1 - g₁) g₂ (1 - g₂)
  | .s62 => polyS62 g₁ (1 - g₁) g₂ (1 - g₂)
  | .s63 => polyS63 g₁ (1 - g₁) g₂ (1 - g₂)
  | .s64 => polyS64 g₁ (1 - g₁) g₂ (1 - g₂)
  | .s75 => polyS75 g₁ (1 - g₁) g₂ (1 - g₂)
  | .s76 => 0
  | .s06 => polyS60 (1 - g₁) g₂
  | .s16 => polyS61 (1 - g₁) g₁ (1 - g₂) g₂
  | .s26 => polyS62 (1 - g₁) g₁ (1 - g₂) g₂
  | .s36 => polyS63 (1 - g₁) g₁ (1 - g₂) g₂
  | .s46 => polyS64 (1 - g₁) g₁ (1 - g₂) g₂
  | .s57 => polyS75 (1 - g₁) g₁ (1 - g₂) g₂
  | .s67 => 0

/-- Unfolding formula for `Papers.arxiv_2605_04867.setScoreBaseProb`. -/
lemma setScoreBaseProb_def (g₁ g₂ : ℝ) (sc : SetScore) :
    setScoreBaseProb g₁ g₂ sc = match sc with
      | .s60 => polyS60 g₁ (1 - g₂)
      | .s61 => polyS61 g₁ (1 - g₁) g₂ (1 - g₂)
      | .s62 => polyS62 g₁ (1 - g₁) g₂ (1 - g₂)
      | .s63 => polyS63 g₁ (1 - g₁) g₂ (1 - g₂)
      | .s64 => polyS64 g₁ (1 - g₁) g₂ (1 - g₂)
      | .s75 => polyS75 g₁ (1 - g₁) g₂ (1 - g₂)
      | .s76 => 0
      | .s06 => polyS60 (1 - g₁) g₂
      | .s16 => polyS61 (1 - g₁) g₁ (1 - g₂) g₂
      | .s26 => polyS62 (1 - g₁) g₁ (1 - g₂) g₂
      | .s36 => polyS63 (1 - g₁) g₁ (1 - g₂) g₂
      | .s46 => polyS64 (1 - g₁) g₁ (1 - g₂) g₂
      | .s57 => polyS75 (1 - g₁) g₁ (1 - g₂) g₂
      | .s67 => 0 := rfl

@[simp, grind =] lemma setScoreBaseProb_s76 (g₁ g₂ : ℝ) : setScoreBaseProb g₁ g₂ .s76 = 0 := rfl
@[simp, grind =] lemma setScoreBaseProb_s67 (g₁ g₂ : ℝ) : setScoreBaseProb g₁ g₂ .s67 = 0 := rfl

/-- Probability of reaching `6-6` (and hence playing a tiebreak) as the complement of the 12
non-tiebreak terminal set-score probabilities. -/
def setReachSixSix (g₁ g₂ : ℝ) : ℝ :=
  1 - (setScoreBaseProb g₁ g₂ .s60 + setScoreBaseProb g₁ g₂ .s61 +
    setScoreBaseProb g₁ g₂ .s62 + setScoreBaseProb g₁ g₂ .s63 +
    setScoreBaseProb g₁ g₂ .s64 + setScoreBaseProb g₁ g₂ .s06 +
    setScoreBaseProb g₁ g₂ .s16 + setScoreBaseProb g₁ g₂ .s26 +
    setScoreBaseProb g₁ g₂ .s36 + setScoreBaseProb g₁ g₂ .s46 +
    setScoreBaseProb g₁ g₂ .s75 + setScoreBaseProb g₁ g₂ .s57)

/-- Unfolding formula for `Papers.arxiv_2605_04867.setReachSixSix`. -/
lemma setReachSixSix_def (g₁ g₂ : ℝ) :
    setReachSixSix g₁ g₂ = 1 - (setScoreBaseProb g₁ g₂ .s60 + setScoreBaseProb g₁ g₂ .s61 +
      setScoreBaseProb g₁ g₂ .s62 + setScoreBaseProb g₁ g₂ .s63 +
      setScoreBaseProb g₁ g₂ .s64 + setScoreBaseProb g₁ g₂ .s06 +
      setScoreBaseProb g₁ g₂ .s16 + setScoreBaseProb g₁ g₂ .s26 +
      setScoreBaseProb g₁ g₂ .s36 + setScoreBaseProb g₁ g₂ .s46 +
      setScoreBaseProb g₁ g₂ .s75 + setScoreBaseProb g₁ g₂ .s57) := rfl

/-- Expresses `setReachSixSix` as `1` minus the sum of `setScoreBaseProb` over all `SetScore`s. -/
lemma setReachSixSix_eq_one_sub_sum (g₁ g₂ : ℝ) :
    setReachSixSix g₁ g₂ = 1 - ∑ sc : SetScore, setScoreBaseProb g₁ g₂ sc := by
  rw [setReachSixSix, sum_setScore]; simp only [setScoreBaseProb]; ring

/-- Predicate identifying unfinished pre-tiebreak set scores `(a, b)` in the 12-game set
Markov chain. -/
def isUnfinishedSetState (a b : ℕ) : Bool :=
  (a ≤ 5 && b ≤ 5) || (a == 6 && b == 5) || (a == 5 && b == 6)

/-- Unfolding formula for `Papers.arxiv_2605_04867.isUnfinishedSetState`. -/
lemma isUnfinishedSetState_def (a b : ℕ) :
    isUnfinishedSetState a b = ((a ≤ 5 && b ≤ 5) || (a == 6 && b == 5) || (a == 5 && b == 6)) := rfl

/-- Probability that the initial server wins the `(n + 1)`-st game (0-indexed game `n`) when the
initial server holds with probability `g₁` and the receiver holds with probability `g₂`. -/
def setStepProb (g₁ g₂ : ℝ) (n : ℕ) : ℝ := if Even n then g₁ else 1 - g₂

/-- Unfolding formula for `Papers.arxiv_2605_04867.setStepProb`. -/
lemma setStepProb_def (g₁ g₂ : ℝ) (n : ℕ) :
    setStepProb g₁ g₂ n = if Even n then g₁ else 1 - g₂ := rfl

/-- 12-game Markov chain dynamic program giving the probability of reaching score `(a, b)` from
`(0, 0)` prior to any tiebreak. -/
def setReachDP (g₁ g₂ : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | a + 1, 0 =>
      if isUnfinishedSetState a 0 then setReachDP g₁ g₂ a 0 * setStepProb g₁ g₂ a else 0
  | 0, b + 1 =>
      if isUnfinishedSetState 0 b then setReachDP g₁ g₂ 0 b * (1 - setStepProb g₁ g₂ b) else 0
  | a + 1, b + 1 =>
      (if isUnfinishedSetState a (b + 1) then
        setReachDP g₁ g₂ a (b + 1) * setStepProb g₁ g₂ (a + b + 1) else 0) +
      (if isUnfinishedSetState (a + 1) b then
        setReachDP g₁ g₂ (a + 1) b * (1 - setStepProb g₁ g₂ (a + b + 1)) else 0)
termination_by a b => a + b

@[simp, grind =] lemma setReachDP_zero_zero (g₁ g₂ : ℝ) : setReachDP g₁ g₂ 0 0 = 1 := by
  rw [setReachDP]

@[simp, grind =] lemma setReachDP_succ_zero (g₁ g₂ : ℝ) (a : ℕ) :
    setReachDP g₁ g₂ (a + 1) 0 =
      if isUnfinishedSetState a 0 then setReachDP g₁ g₂ a 0 * setStepProb g₁ g₂ a else 0 := by
  rw [setReachDP]

@[simp, grind =] lemma setReachDP_zero_succ (g₁ g₂ : ℝ) (b : ℕ) :
    setReachDP g₁ g₂ 0 (b + 1) =
      if isUnfinishedSetState 0 b then
        setReachDP g₁ g₂ 0 b * (1 - setStepProb g₁ g₂ b) else 0 := by
  rw [setReachDP]

@[simp, grind =] lemma setReachDP_succ_succ (g₁ g₂ : ℝ) (a b : ℕ) :
    setReachDP g₁ g₂ (a + 1) (b + 1) =
      (if isUnfinishedSetState a (b + 1) then
        setReachDP g₁ g₂ a (b + 1) * setStepProb g₁ g₂ (a + b + 1) else 0) +
      (if isUnfinishedSetState (a + 1) b then
        setReachDP g₁ g₂ (a + 1) b * (1 - setStepProb g₁ g₂ (a + b + 1)) else 0) := by
  rw [setReachDP]

/-- Unfolding formula for `Papers.arxiv_2605_04867.setReachDP`. -/
lemma setReachDP_def (g₁ g₂ : ℝ) (a b : ℕ) :
    setReachDP g₁ g₂ a b = match a, b with
      | 0, 0 => 1
      | a' + 1, 0 =>
          if isUnfinishedSetState a' 0 then setReachDP g₁ g₂ a' 0 * setStepProb g₁ g₂ a' else 0
      | 0, b' + 1 =>
          if isUnfinishedSetState 0 b' then
            setReachDP g₁ g₂ 0 b' * (1 - setStepProb g₁ g₂ b') else 0
      | a' + 1, b' + 1 =>
          (if isUnfinishedSetState a' (b' + 1) then
            setReachDP g₁ g₂ a' (b' + 1) * setStepProb g₁ g₂ (a' + b' + 1) else 0) +
          (if isUnfinishedSetState (a' + 1) b' then
            setReachDP g₁ g₂ (a' + 1) b' * (1 - setStepProb g₁ g₂ (a' + b' + 1)) else 0) := by
  cases a <;> cases b <;> [exact setReachDP_zero_zero g₁ g₂; exact setReachDP_zero_succ g₁ g₂ _;
    exact setReachDP_succ_zero g₁ g₂ _; exact setReachDP_succ_succ g₁ g₂ _ _]

private lemma setStepProb_mem_Icc {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ Set.Icc 0 1)
    (hg₂ : g₂ ∈ Set.Icc 0 1) (n : ℕ) : setStepProb g₁ g₂ n ∈ Set.Icc 0 1 := by
  rw [setStepProb]; split_ifs
  · exact hg₁
  · exact ⟨sub_nonneg.mpr hg₂.2, sub_le_self 1 hg₂.1⟩

/-- Every probability computed by `setReachDP` is nonnegative for `g₁, g₂ ∈ [0, 1]`. -/
lemma setReachDP_nonneg {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ Set.Icc 0 1) (hg₂ : g₂ ∈ Set.Icc 0 1)
    (a b : ℕ) : 0 ≤ setReachDP g₁ g₂ a b := by
  have hmain : ∀ n a b : ℕ, a + b = n → 0 ≤ setReachDP g₁ g₂ a b := by
    intro n; induction n with
    | zero =>
      intro a b hab; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
      rw [setReachDP_zero_zero]; exact zero_le_one
    | succ n ih =>
      intro a b hab; rcases a with _ | a' <;> rcases b with _ | b'
      · omega
      · rw [setReachDP_zero_succ]; split_ifs
        · exact mul_nonneg (ih 0 b' (by omega)) (sub_nonneg.mpr (setStepProb_mem_Icc hg₁ hg₂ b').2)
        · exact le_rfl
      · rw [setReachDP_succ_zero]; split_ifs
        · exact mul_nonneg (ih a' 0 (by omega)) (setStepProb_mem_Icc hg₁ hg₂ a').1
        · exact le_rfl
      · rw [setReachDP_succ_succ]; refine add_nonneg ?_ ?_
        · split_ifs
          · exact mul_nonneg (ih a' (b' + 1) (by omega)) (setStepProb_mem_Icc hg₁ hg₂ _).1
          · exact le_rfl
        · split_ifs
          · exact mul_nonneg (ih (a' + 1) b' (by omega))
              (sub_nonneg.mpr (setStepProb_mem_Icc hg₁ hg₂ _).2)
          · exact le_rfl
  exact hmain (a + b) a b rfl

private lemma isUnfinishedSetState_of_le_five {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) :
    isUnfinishedSetState a b = true := by simp [isUnfinishedSetState, ha, hb]

private def binProb (e : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose e k : ℝ) * p ^ k * (1 - p) ^ (e - k)

private lemma binProb_succ_zero (e : ℕ) (p : ℝ) :
    binProb (e + 1) p 0 = binProb e p 0 * (1 - p) := by simp [binProb, pow_succ]

private lemma binProb_succ_succ (e k : ℕ) (p : ℝ) :
    binProb (e + 1) p (k + 1) = binProb e p k * p + binProb e p (k + 1) * (1 - p) := by
  by_cases hke : k + 1 ≤ e
  · have h1 : e + 1 - (k + 1) = e - k := by omega
    have h2 : e - k = e - (k + 1) + 1 := by omega
    simp only [binProb, Nat.choose_succ_succ, Nat.cast_add, h1]; rw [h2, pow_succ, pow_succ]; ring
  · have hlt : e < k + 1 := by omega
    rw [binProb, Nat.choose_succ_succ]
    by_cases hke2 : k ≤ e
    · have heq : k = e := by omega
      subst heq; simp [binProb]; ring
    · have hlt2 : e < k := by omega
      simp [binProb, Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt2]

private lemma setBinomProb_rec_even_succ {g₁ g₂ : ℝ} (e o a' : ℕ) :
    ∑ k ∈ Finset.range (a' + 2), binProb (e + 1) g₁ k * binProb o (1 - g₂) (a' + 1 - k) =
      g₁ * (∑ k ∈ Finset.range (a' + 1), binProb e g₁ k * binProb o (1 - g₂) (a' - k)) +
      (1 - g₁) *
        (∑ k ∈ Finset.range (a' + 2), binProb e g₁ k * binProb o (1 - g₂) (a' + 1 - k)) := by
  rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, binProb_succ_zero]
  have hsub : ∀ x : ℕ, a' + 1 - (x + 1) = a' - x := fun x ↦ by omega
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [hsub x, binProb_succ_succ]]
  simp only [add_mul, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ Finset.range (a' + 1), binProb e g₁ x * g₁ * binProb o (1 - g₂) (a' - x) =
      g₁ * ∑ k ∈ Finset.range (a' + 1), binProb e g₁ k * binProb o (1 - g₂) (a' - k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : (∑ x ∈ Finset.range (a' + 1),
        binProb e g₁ (x + 1) * (1 - g₁) * binProb o (1 - g₂) (a' - x)) +
        binProb e g₁ 0 * (1 - g₁) * binProb o (1 - g₂) (a' + 1) =
      (1 - g₁) * ∑ k ∈ Finset.range (a' + 2), binProb e g₁ k * binProb o (1 - g₂) (a' + 1 - k) := by
    conv_rhs => rw [Finset.mul_sum, Finset.sum_range_succ', Nat.sub_zero]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ ?_) (by ring)
    rw [hsub x]; ring
  rw [h1, ← h2]; ring

private lemma setBinomProb_rec_odd_succ {g₁ g₂ : ℝ} (e o a' : ℕ) :
    ∑ k ∈ Finset.range (a' + 2), binProb e g₁ k * binProb (o + 1) (1 - g₂) (a' + 1 - k) =
      (1 - g₂) * (∑ k ∈ Finset.range (a' + 1), binProb e g₁ k * binProb o (1 - g₂) (a' - k)) +
      g₂ * (∑ k ∈ Finset.range (a' + 2), binProb e g₁ k * binProb o (1 - g₂) (a' + 1 - k)) := by
  rw [Finset.sum_range_succ]; simp only [Nat.sub_self, binProb_succ_zero]
  have hsub : ∀ x ∈ Finset.range (a' + 1), a' + 1 - x = (a' - x) + 1 := fun x hx ↦ by
    rw [Finset.mem_range] at hx; omega
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hsub x hx, binProb_succ_succ]]
  simp only [mul_add, Finset.sum_add_distrib, sub_sub_cancel]
  have h1 : ∑ x ∈ Finset.range (a' + 1),
        binProb e g₁ x * (binProb o (1 - g₂) (a' - x) * (1 - g₂)) =
      (1 - g₂) * ∑ k ∈ Finset.range (a' + 1), binProb e g₁ k * binProb o (1 - g₂) (a' - k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : (∑ x ∈ Finset.range (a' + 1),
        binProb e g₁ x * (binProb o (1 - g₂) (a' - x + 1) * g₂)) +
        binProb e g₁ (a' + 1) * (binProb o (1 - g₂) 0 * g₂) =
      g₂ * ∑ k ∈ Finset.range (a' + 2), binProb e g₁ k * binProb o (1 - g₂) (a' + 1 - k) := by
    conv_rhs => rw [Finset.mul_sum, Finset.sum_range_succ, Nat.sub_self]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (by ring)
    rw [hsub x hx]; ring
  rw [h1, ← h2]; ring

private def setBinomProb (g₁ g₂ : ℝ) (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (a + 1),
    binProb ((a + b + 1) / 2) g₁ k * binProb ((a + b) / 2) (1 - g₂) (a - k)

private lemma setBinomProb_overflow {g₁ g₂ : ℝ} (e o a' : ℕ) (heo : e + o = a') :
    ∑ k ∈ Finset.range (a' + 2), binProb e g₁ k * binProb o (1 - g₂) (a' + 1 - k) = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rcases (by omega : e < k ∨ o < a' + 1 - k) with h1 | h2
  · simp [binProb, Nat.choose_eq_zero_of_lt h1]
  · simp [binProb, Nat.choose_eq_zero_of_lt h2]

private lemma setReachDP_eq_setBinomProb (g₁ g₂ : ℝ) :
    ∀ n a b : ℕ, a + b = n → a ≤ 5 → b ≤ 5 → setReachDP g₁ g₂ a b = setBinomProb g₁ g₂ a b := by
  intro n; induction n with
  | zero =>
    intro a b hab _ _; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    simp [setReachDP_zero_zero, setBinomProb, binProb]
  | succ n ih =>
    intro a b hab ha5 hb5; rcases a with _ | a' <;> rcases b with _ | b'
    · omega
    · rw [setReachDP_zero_succ, isUnfinishedSetState_of_le_five (by omega) (by omega)]
      simp only [↓reduceIte]; rw [ih 0 b' (by omega) (by omega) (by omega)]
      simp only [setBinomProb, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        setStepProb]
      rcases Nat.even_or_odd b' with hb_even | hb_odd
      · have ⟨m, hm⟩ := hb_even
        rw [show (b' + 1 + 1) / 2 = (b' + 1) / 2 + 1 by omega, show (b' + 1) / 2 = b' / 2 by omega]
        simp only [hb_even, ↓reduceIte, binProb_succ_zero]; ring
      · have hb_ne : ¬ Even b' := Nat.not_even_iff_odd.mpr hb_odd
        have ⟨m, hm⟩ := hb_odd
        rw [show (b' + 1 + 1) / 2 = (b' + 1) / 2 by omega, show (b' + 1) / 2 = b' / 2 + 1 by omega]
        simp only [hb_ne, ↓reduceIte, binProb_succ_zero]; ring
    · rw [setReachDP_succ_zero, isUnfinishedSetState_of_le_five (by omega) (by omega)]
      simp only [↓reduceIte]; rw [ih a' 0 (by omega) (by omega) (by omega)]
      simp only [setBinomProb, add_zero, setStepProb]
      rcases Nat.even_or_odd a' with ha_even | ha_odd
      · have ⟨m, hm⟩ := ha_even
        rw [show (a' + 1 + 1) / 2 = (a' + 1) / 2 + 1 by omega, show (a' + 1) / 2 = a' / 2 by omega]
        simp only [ha_even, ↓reduceIte, setBinomProb_rec_even_succ,
          setBinomProb_overflow (a' / 2) (a' / 2) a' (by omega)]; ring
      · have ha_ne : ¬ Even a' := Nat.not_even_iff_odd.mpr ha_odd
        have ⟨m, hm⟩ := ha_odd
        rw [show (a' + 1 + 1) / 2 = (a' + 1) / 2 by omega, show (a' + 1) / 2 = a' / 2 + 1 by omega]
        simp only [ha_ne, ↓reduceIte, setBinomProb_rec_odd_succ,
          setBinomProb_overflow (a' / 2 + 1) (a' / 2) a' (by omega)]; ring
    · rw [setReachDP_succ_succ, isUnfinishedSetState_of_le_five (by omega) (by omega),
        isUnfinishedSetState_of_le_five (by omega) (by omega)]
      simp only [↓reduceIte]
      rw [ih a' (b' + 1) (by omega) (by omega) (by omega),
        ih (a' + 1) b' (by omega) (by omega) (by omega)]
      simp only [setBinomProb, setStepProb, show a' + (b' + 1) = a' + b' + 1 by omega,
        show a' + 1 + b' = a' + b' + 1 by omega,
        show a' + 1 + (b' + 1) = a' + b' + 1 + 1 by omega]
      rcases Nat.even_or_odd (a' + b' + 1) with hn_even | hn_odd
      · have ⟨m, hm⟩ := hn_even
        rw [show (a' + b' + 1 + 1 + 1) / 2 = (a' + b' + 1 + 1) / 2 + 1 by omega,
          show (a' + b' + 1 + 1) / 2 = (a' + b' + 1) / 2 by omega]
        simp only [hn_even, ↓reduceIte, setBinomProb_rec_even_succ]; ring
      · have hn_ne : ¬ Even (a' + b' + 1) := Nat.not_even_iff_odd.mpr hn_odd
        have ⟨m, hm⟩ := hn_odd
        rw [show (a' + b' + 1 + 1 + 1) / 2 = (a' + b' + 1 + 1) / 2 by omega,
          show (a' + b' + 1 + 1) / 2 = (a' + b' + 1) / 2 + 1 by omega]
        simp only [hn_ne, ↓reduceIte, setBinomProb_rec_odd_succ]; ring

private lemma setReachDP_six_lt_five (g₁ g₂ : ℝ) {b : ℕ} (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    setReachDP g₁ g₂ 6 b = setBinomProb g₁ g₂ 5 b * setStepProb g₁ g₂ (5 + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [setReachDP_succ_succ]
  have hf1 := isUnfinishedSetState_of_le_five (a := 5) (b := b' + 1) (by omega) (by omega)
  have hf2 : isUnfinishedSetState 6 b' = false := by simp [isUnfinishedSetState]; omega
  simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true, add_zero]
  rw [setReachDP_eq_setBinomProb g₁ g₂ (5 + (b' + 1)) 5 (b' + 1) rfl (by omega) (by omega),
    show 5 + b' + 1 = 5 + (b' + 1) by omega]

private lemma setReachDP_lt_five_six (g₁ g₂ : ℝ) {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    setReachDP g₁ g₂ a 6 = setBinomProb g₁ g₂ a 5 * (1 - setStepProb g₁ g₂ (a + 5)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [setReachDP_succ_succ]
  have hf1 : isUnfinishedSetState a' 6 = false := by simp [isUnfinishedSetState]; omega
  have hf2 := isUnfinishedSetState_of_le_five (a := a' + 1) (b := 5) (by omega) (by omega)
  simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true, zero_add]
  rw [setReachDP_eq_setBinomProb g₁ g₂ (a' + 1 + 5) (a' + 1) 5 rfl (by omega) (by omega),
    show a' + 5 + 1 = a' + 1 + 5 by omega]

private lemma setReachDP_six_five (g₁ g₂ : ℝ) :
    setReachDP g₁ g₂ 6 5 = setBinomProb g₁ g₂ 5 5 * g₁ := by
  rw [setReachDP_succ_succ]
  have hf1 : isUnfinishedSetState 5 5 = true := by decide
  have hf2 : isUnfinishedSetState 6 4 = false := by decide
  have hev : Even (5 + 4 + 1) := by decide
  simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true, add_zero, setStepProb, hev]
  exact congrArg (· * g₁) (setReachDP_eq_setBinomProb g₁ g₂ 10 5 5 rfl (by omega) (by omega))

private lemma setReachDP_five_six (g₁ g₂ : ℝ) :
    setReachDP g₁ g₂ 5 6 = setBinomProb g₁ g₂ 5 5 * (1 - g₁) := by
  rw [setReachDP_succ_succ]
  have hf1 : isUnfinishedSetState 4 6 = false := by decide
  have hf2 : isUnfinishedSetState 5 5 = true := by decide
  have hev : Even (4 + 5 + 1) := by decide
  simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true, zero_add, setStepProb, hev]
  exact congrArg (· * (1 - g₁)) (setReachDP_eq_setBinomProb g₁ g₂ 10 5 5 rfl (by omega) (by omega))

private lemma setBinomProb_five_five (g₁ g₂ : ℝ) :
    setBinomProb g₁ g₂ 5 5 =
      100 * g₁ ^ 2 * (1 - g₁) ^ 3 * g₂ ^ 2 * (1 - g₂) ^ 3 +
      100 * g₁ ^ 3 * (1 - g₁) ^ 2 * g₂ ^ 3 * (1 - g₂) ^ 2 +
      25 * g₁ * (1 - g₁) ^ 4 * g₂ * (1 - g₂) ^ 4 +
      25 * g₁ ^ 4 * (1 - g₁) * g₂ ^ 4 * (1 - g₂) +
      (1 - g₁) ^ 5 * (1 - g₂) ^ 5 + g₁ ^ 5 * g₂ ^ 5 := by
  simp only [setBinomProb, binProb, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring

/-- Agreement between the 12-game Markov chain dynamic program and the Newton-Keller
polynomials on all 12 non-tiebreak terminal set scores. -/
theorem setReachDP_eq_baseProb (g₁ g₂ : ℝ) (sc : SetScore)
    (hsc1 : sc ≠ .s76) (hsc2 : sc ≠ .s67) :
    setReachDP g₁ g₂ sc.firstGames sc.secondGames = setScoreBaseProb g₁ g₂ sc := by
  cases sc with
  | s76 => exact (hsc1 rfl).elim
  | s67 => exact (hsc2 rfl).elim
  | s60 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS60]
    rw [setReachDP_succ_zero, isUnfinishedSetState_of_le_five (by omega) (by omega)]
    have hodd : ¬ Even 5 := by decide
    simp only [↓reduceIte, setStepProb, hodd,
      setReachDP_eq_setBinomProb g₁ g₂ 5 5 0 rfl (by omega) (by omega),
      setBinomProb, binProb, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s61 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS61]
    rw [setReachDP_six_lt_five g₁ g₂ (by omega) (by omega)]
    have hev : Even (5 + 1) := by decide
    simp only [setStepProb, hev, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s62 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS62]
    rw [setReachDP_six_lt_five g₁ g₂ (by omega) (by omega)]
    have hodd : ¬ Even (5 + 2) := by decide
    simp only [setStepProb, hodd, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s63 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS63]
    rw [setReachDP_six_lt_five g₁ g₂ (by omega) (by omega)]
    have hev : Even (5 + 3) := by decide
    simp only [setStepProb, hev, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s64 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS64]
    rw [setReachDP_six_lt_five g₁ g₂ (by omega) (by omega)]
    have hodd : ¬ Even (5 + 4) := by decide
    simp only [setStepProb, hodd, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s75 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS75]
    rw [setReachDP_succ_succ]
    have hf1 : isUnfinishedSetState 6 5 = true := by decide
    have hf2 : isUnfinishedSetState 7 4 = false := by decide
    have hodd : ¬ Even (6 + 4 + 1) := by decide
    simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true, add_zero, setStepProb, hodd]
    rw [show (4 + 1 : ℕ) = 5 from rfl, setReachDP_six_five, setBinomProb_five_five]; ring
  | s06 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS60]
    rw [setReachDP_zero_succ, isUnfinishedSetState_of_le_five (by omega) (by omega)]
    have hodd : ¬ Even 5 := by decide
    simp only [↓reduceIte, setStepProb, hodd,
      setReachDP_eq_setBinomProb g₁ g₂ 5 0 5 rfl (by omega) (by omega),
      setBinomProb, binProb, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right]; ring
  | s16 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS61]
    rw [setReachDP_lt_five_six g₁ g₂ (by omega) (by omega)]
    have hev : Even (1 + 5) := by decide
    simp only [setStepProb, hev, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s26 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS62]
    rw [setReachDP_lt_five_six g₁ g₂ (by omega) (by omega)]
    have hodd : ¬ Even (2 + 5) := by decide
    simp only [setStepProb, hodd, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s36 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS63]
    rw [setReachDP_lt_five_six g₁ g₂ (by omega) (by omega)]
    have hev : Even (3 + 5) := by decide
    simp only [setStepProb, hev, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s46 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS64]
    rw [setReachDP_lt_five_six g₁ g₂ (by omega) (by omega)]
    have hodd : ¬ Even (4 + 5) := by decide
    simp only [setStepProb, hodd, ↓reduceIte, setBinomProb, binProb, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ]; ring
  | s57 =>
    simp only [SetScore.firstGames_def, SetScore.secondGames_def, setScoreBaseProb, polyS75]
    rw [setReachDP_succ_succ]
    have hf1 : isUnfinishedSetState 4 7 = false := by decide
    have hf2 : isUnfinishedSetState 5 6 = true := by decide
    have hodd : ¬ Even (4 + 6 + 1) := by decide
    simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true, zero_add, setStepProb, hodd]
    rw [show (4 + 1 : ℕ) = 5 from rfl, setReachDP_five_six, setBinomProb_five_five]; ring

/-- The Markov-chain probability of reaching `6-6` coincides with `setReachSixSix g₁ g₂`. -/
theorem setReachDP_6_6_eq (g₁ g₂ : ℝ) : setReachDP g₁ g₂ 6 6 = setReachSixSix g₁ g₂ := by
  rw [setReachDP_succ_succ]
  have hf1 : isUnfinishedSetState 5 6 = true := by decide
  have hf2 : isUnfinishedSetState 6 5 = true := by decide
  have hodd : ¬ Even (5 + 5 + 1) := by decide
  simp only [hf1, hf2, ↓reduceIte, setStepProb, hodd]
  rw [show (5 + 1 : ℕ) = 6 from rfl, setReachDP_five_six, setReachDP_six_five,
    setBinomProb_five_five, setReachSixSix]
  simp only [setScoreBaseProb, polyS60, polyS61, polyS62, polyS63, polyS64, polyS75]; ring

/-- Nonnegativity of `setReachSixSix g₁ g₂` for game-hold probabilities in `[0, 1]`. -/
lemma setReachSixSix_nonneg {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ Set.Icc 0 1) (hg₂ : g₂ ∈ Set.Icc 0 1) :
    0 ≤ setReachSixSix g₁ g₂ := by
  rw [← setReachDP_6_6_eq]; exact setReachDP_nonneg hg₁ hg₂ 6 6

private lemma setScoreBaseProb_nonneg {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ Set.Icc 0 1)
    (hg₂ : g₂ ∈ Set.Icc 0 1) (sc : SetScore) : 0 ≤ setScoreBaseProb g₁ g₂ sc := by
  by_cases h1 : sc = .s76
  · subst h1; simp
  · by_cases h2 : sc = .s67
    · subst h2; simp
    · rw [← setReachDP_eq_baseProb g₁ g₂ sc h1 h2]
      exact setReachDP_nonneg hg₁ hg₂ sc.firstGames sc.secondGames

/-- Terminal set-score distribution parameterized by `ga` (prob. `A` holds serve), `gb`
(prob. `B` holds serve), tiebreak win probability `tA` for `A`, and initial server `σ`. -/
def setScoreDistOfProbs (ga gb tA : ℝ) (σ : Server) (sc : SetScore) : ℝ :=
  match σ with
  | .A => match sc with
      | .s76 => setReachSixSix ga gb * tA
      | .s67 => setReachSixSix ga gb * (1 - tA)
      | _ => setScoreBaseProb ga gb sc
  | .B => match sc with
      | .s76 => setReachSixSix gb ga * (1 - tA)
      | .s67 => setReachSixSix gb ga * tA
      | _ => setScoreBaseProb gb ga sc

/-- Unfolding formula for `Papers.arxiv_2605_04867.setScoreDistOfProbs`. -/
lemma setScoreDistOfProbs_def (ga gb tA : ℝ) (σ : Server) (sc : SetScore) :
    setScoreDistOfProbs ga gb tA σ sc =
      match σ with
      | .A => match sc with
          | .s76 => setReachSixSix ga gb * tA
          | .s67 => setReachSixSix ga gb * (1 - tA)
          | _ => setScoreBaseProb ga gb sc
      | .B => match sc with
          | .s76 => setReachSixSix gb ga * (1 - tA)
          | .s67 => setReachSixSix gb ga * tA
          | _ => setScoreBaseProb gb ga sc := rfl

/-- For `ga, gb, tA ∈ [0, 1]`, `setScoreDistOfProbs ga gb tA σ` is a finite probability
distribution on `SetScore`. -/
theorem isProbDist_setScoreDistOfProbs {ga gb tA : ℝ} (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    IsProbDist (setScoreDistOfProbs ga gb tA σ) := by
  rw [isProbDist_iff]; refine ⟨fun sc ↦ ?_, ?_⟩
  · cases σ <;> cases sc <;> simp only [setScoreDistOfProbs]
    all_goals first
      | exact setScoreBaseProb_nonneg hga hgb _
      | exact setScoreBaseProb_nonneg hgb hga _
      | exact mul_nonneg (setReachSixSix_nonneg hga hgb) ht.1
      | exact mul_nonneg (setReachSixSix_nonneg hga hgb) (sub_nonneg.mpr ht.2)
      | exact mul_nonneg (setReachSixSix_nonneg hgb hga) (sub_nonneg.mpr ht.2)
      | exact mul_nonneg (setReachSixSix_nonneg hgb hga) ht.1
  · rw [sum_setScore]; cases σ <;> simp only [setScoreDistOfProbs, setReachSixSix] <;> ring

/-- Canonical `PMF SetScore` associated to `setScoreDistOfProbs` for parameters
`ga, gb, tA ∈ [0, 1]`. -/
noncomputable def setScorePMFOfProbs (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) : PMF SetScore :=
  (isProbDist_setScoreDistOfProbs hga hgb ht σ).toPMF

/-- Unfolding formula for `Papers.arxiv_2605_04867.setScorePMFOfProbs`. -/
lemma setScorePMFOfProbs_def (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    setScorePMFOfProbs ga gb tA hga hgb ht σ =
      (isProbDist_setScoreDistOfProbs hga hgb ht σ).toPMF := rfl

@[simp, grind =] lemma setScorePMFOfProbs_apply (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) (sc : SetScore) :
    setScorePMFOfProbs ga gb tA hga hgb ht σ sc =
      ENNReal.ofReal (setScoreDistOfProbs ga gb tA σ sc) := rfl

end SetMarkovAndDist

section NewtonKellerAndInvariance

/-- Symmetry of the `6-6` tiebreak-reaching probability under swapping initial server. -/
lemma setReachSixSix_symm (ga gb : ℝ) : setReachSixSix ga gb = setReachSixSix gb ga := by
  simp only [setReachSixSix, setScoreBaseProb, polyS60, polyS61, polyS62, polyS63, polyS64, polyS75]
  ring

/-- Newton-Keller identity `\mathcal{S}_{60}^A = \mathcal{S}_{06}^B`. -/
lemma setScoreDistOfProbs_A_s60 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s60 = setScoreDistOfProbs ga gb tA .B .s06 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS60]; ring

/-- Newton-Keller identity `\mathcal{S}_{75}^A = \mathcal{S}_{57}^B`. -/
lemma setScoreDistOfProbs_A_s75 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s75 = setScoreDistOfProbs ga gb tA .B .s57 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS75]; ring

/-- Newton-Keller identity `\mathcal{S}_{76}^A = \mathcal{S}_{67}^B`. -/
lemma setScoreDistOfProbs_A_s76 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s76 = setScoreDistOfProbs ga gb tA .B .s67 := by
  simp only [setScoreDistOfProbs]; rw [setReachSixSix_symm]

/-- Swapped Newton-Keller identity `\mathcal{S}_{06}^A = \mathcal{S}_{60}^B`. -/
lemma setScoreDistOfProbs_A_s06 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s06 = setScoreDistOfProbs ga gb tA .B .s60 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS60]; ring

/-- Swapped Newton-Keller identity `\mathcal{S}_{57}^A = \mathcal{S}_{75}^B`. -/
lemma setScoreDistOfProbs_A_s57 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s57 = setScoreDistOfProbs ga gb tA .B .s75 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS75]; ring

/-- Swapped Newton-Keller identity `\mathcal{S}_{67}^A = \mathcal{S}_{76}^B`. -/
lemma setScoreDistOfProbs_A_s67 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s67 = setScoreDistOfProbs ga gb tA .B .s76 := by
  simp only [setScoreDistOfProbs]; rw [setReachSixSix_symm]

/-- Newton-Keller identity `\mathcal{S}_{61}^A + \mathcal{S}_{62}^A =
\mathcal{S}_{16}^B + \mathcal{S}_{26}^B`. -/
lemma setScoreDistOfProbs_A_s61_add_s62 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s61 + setScoreDistOfProbs ga gb tA .A .s62 =
      setScoreDistOfProbs ga gb tA .B .s16 + setScoreDistOfProbs ga gb tA .B .s26 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS61, polyS62]; ring

/-- Newton-Keller identity `\mathcal{S}_{63}^A + \mathcal{S}_{64}^A =
\mathcal{S}_{36}^B + \mathcal{S}_{46}^B`. -/
lemma setScoreDistOfProbs_A_s63_add_s64 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s63 + setScoreDistOfProbs ga gb tA .A .s64 =
      setScoreDistOfProbs ga gb tA .B .s36 + setScoreDistOfProbs ga gb tA .B .s46 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS63, polyS64]; ring

/-- Swapped Newton-Keller identity `\mathcal{S}_{16}^A + \mathcal{S}_{26}^A =
\mathcal{S}_{61}^B + \mathcal{S}_{62}^B`. -/
lemma setScoreDistOfProbs_A_s16_add_s26 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s16 + setScoreDistOfProbs ga gb tA .A .s26 =
      setScoreDistOfProbs ga gb tA .B .s61 + setScoreDistOfProbs ga gb tA .B .s62 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS61, polyS62]; ring

/-- Swapped Newton-Keller identity `\mathcal{S}_{36}^A + \mathcal{S}_{46}^A =
\mathcal{S}_{63}^B + \mathcal{S}_{64}^B`. -/
lemma setScoreDistOfProbs_A_s36_add_s46 (ga gb tA : ℝ) :
    setScoreDistOfProbs ga gb tA .A .s36 + setScoreDistOfProbs ga gb tA .A .s46 =
      setScoreDistOfProbs ga gb tA .B .s63 + setScoreDistOfProbs ga gb tA .B .s64 := by
  simp only [setScoreDistOfProbs, setScoreBaseProb, polyS63, polyS64]; ring

/-- Probability that player `A` wins the set when `σ` serves first. -/
def setWinProbOfProbs (ga gb tA : ℝ) (σ : Server) : ℝ :=
  ∑ sc : SetScore, if sc.winner σ = .A then setScoreDistOfProbs ga gb tA σ sc else 0

/-- Unfolding formula for `Papers.arxiv_2605_04867.setWinProbOfProbs`. -/
lemma setWinProbOfProbs_def (ga gb tA : ℝ) (σ : Server) :
    setWinProbOfProbs ga gb tA σ =
      ∑ sc : SetScore, if sc.winner σ = .A then setScoreDistOfProbs ga gb tA σ sc else 0 := rfl

/-- Bridge between the `PMF SetScore` measure of `{sc | sc.winner σ = .A}` and
`setWinProbOfProbs`. -/
theorem setWinProbOfProbs_eq_measure (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    (setScorePMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real {sc | sc.winner σ = .A} =
      setWinProbOfProbs ga gb tA σ := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  have hsum :
      ∑ sc : SetScore, Set.indicator {sc | sc.winner σ = .A}
          (fun x ↦ setScorePMFOfProbs ga gb tA hga hgb ht σ x) sc =
        ∑ sc : SetScore, ENNReal.ofReal
          (if sc.winner σ = .A then setScoreDistOfProbs ga gb tA σ sc else 0) := by
    refine Finset.sum_congr rfl fun sc _ ↦ ?_
    by_cases hw : sc.winner σ = .A
    · simp [Set.indicator_of_mem, hw]
    · simp [Set.indicator_of_notMem, hw]
  rw [hsum, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), setWinProbOfProbs]
  refine Finset.sum_congr rfl fun sc _ ↦ ?_
  rw [ENNReal.toReal_ofReal]
  split_ifs
  · exact (isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc
  · exact le_rfl

/-- Newton-Keller set-win invariance: the probability that player `A` wins a set is
independent of which player serves first. -/
theorem setWinProbOfProbs_A_eq_B (ga gb tA : ℝ) :
    setWinProbOfProbs ga gb tA .A = setWinProbOfProbs ga gb tA .B := by
  rw [setWinProbOfProbs, setWinProbOfProbs, sum_setScore, sum_setScore]
  have hwinA :
      (SetScore.s60.winner .A = .A) ∧ (SetScore.s61.winner .A = .A) ∧
      (SetScore.s62.winner .A = .A) ∧ (SetScore.s63.winner .A = .A) ∧
      (SetScore.s64.winner .A = .A) ∧ (SetScore.s75.winner .A = .A) ∧
      (SetScore.s76.winner .A = .A) ∧ (SetScore.s06.winner .A ≠ .A) ∧
      (SetScore.s16.winner .A ≠ .A) ∧ (SetScore.s26.winner .A ≠ .A) ∧
      (SetScore.s36.winner .A ≠ .A) ∧ (SetScore.s46.winner .A ≠ .A) ∧
      (SetScore.s57.winner .A ≠ .A) ∧ (SetScore.s67.winner .A ≠ .A) := by decide
  have hwinB :
      (SetScore.s60.winner .B ≠ .A) ∧ (SetScore.s61.winner .B ≠ .A) ∧
      (SetScore.s62.winner .B ≠ .A) ∧ (SetScore.s63.winner .B ≠ .A) ∧
      (SetScore.s64.winner .B ≠ .A) ∧ (SetScore.s75.winner .B ≠ .A) ∧
      (SetScore.s76.winner .B ≠ .A) ∧ (SetScore.s06.winner .B = .A) ∧
      (SetScore.s16.winner .B = .A) ∧ (SetScore.s26.winner .B = .A) ∧
      (SetScore.s36.winner .B = .A) ∧ (SetScore.s46.winner .B = .A) ∧
      (SetScore.s57.winner .B = .A) ∧ (SetScore.s67.winner .B = .A) := by decide
  simp only [hwinA, hwinB, ↓reduceIte, add_zero, zero_add]
  have h1 := setScoreDistOfProbs_A_s60 ga gb tA
  have h2 := setScoreDistOfProbs_A_s61_add_s62 ga gb tA
  have h3 := setScoreDistOfProbs_A_s63_add_s64 ga gb tA
  have h4 := setScoreDistOfProbs_A_s75 ga gb tA
  have h5 := setScoreDistOfProbs_A_s76 ga gb tA
  linarith

/-- For game-hold probabilities in `(0, 1)` and tiebreak probability in `[0, 1]`, the set-win
probability lies strictly in `(0, 1)`. -/
theorem setWinProbOfProbs_mem_Ioo {ga gb tA : ℝ} (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    setWinProbOfProbs ga gb tA σ ∈ Set.Ioo 0 1 := by
  have hA_eq : setWinProbOfProbs ga gb tA σ = setWinProbOfProbs ga gb tA .A := by
    cases σ
    · rfl
    · exact (setWinProbOfProbs_A_eq_B ga gb tA).symm
  rw [hA_eq]
  have hdist := isProbDist_setScoreDistOfProbs ⟨hga.1.le, hga.2.le⟩ ⟨hgb.1.le, hgb.2.le⟩ ht .A
  have hs60 : 0 < setScoreDistOfProbs ga gb tA .A .s60 := by
    simp only [setScoreDistOfProbs, setScoreBaseProb, polyS60]
    exact pow_pos (mul_pos hga.1 (sub_pos.mpr hgb.2)) 3
  have hs06 : 0 < setScoreDistOfProbs ga gb tA .A .s06 := by
    simp only [setScoreDistOfProbs, setScoreBaseProb, polyS60]
    exact pow_pos (mul_pos (sub_pos.mpr hga.2) hgb.1) 3
  have hle_win : setScoreDistOfProbs ga gb tA .A .s60 ≤ setWinProbOfProbs ga gb tA .A := by
    rw [setWinProbOfProbs]
    have hsingle := Finset.single_le_sum (f := fun sc ↦
        if sc.winner .A = .A then setScoreDistOfProbs ga gb tA .A sc else 0)
      (fun sc _ ↦ by
        split_ifs
        · exact hdist.nonneg sc
        · exact le_rfl)
      (Finset.mem_univ SetScore.s60)
    have hw : SetScore.s60.winner .A = .A := by decide
    simpa [hw] using hsingle
  have hcompl : setWinProbOfProbs ga gb tA .A +
      ∑ sc : SetScore,
        (if sc.winner .A = .A then 0 else setScoreDistOfProbs ga gb tA .A sc) = 1 := by
    rw [setWinProbOfProbs, ← Finset.sum_add_distrib]
    have hsplit : ∑ sc : SetScore,
          ((if sc.winner .A = .A then setScoreDistOfProbs ga gb tA .A sc else 0) +
            (if sc.winner .A = .A then 0 else setScoreDistOfProbs ga gb tA .A sc)) =
        ∑ sc : SetScore, setScoreDistOfProbs ga gb tA .A sc := by
      refine Finset.sum_congr rfl fun sc _ ↦ ?_; split_ifs <;> ring
    rw [hsplit, hdist.sum_eq_one]
  have hle_lose : setScoreDistOfProbs ga gb tA .A .s06 ≤
      ∑ sc : SetScore, (if sc.winner .A = .A then 0 else setScoreDistOfProbs ga gb tA .A sc) := by
    have hsingle := Finset.single_le_sum (f := fun sc ↦
        if sc.winner .A = .A then 0 else setScoreDistOfProbs ga gb tA .A sc)
      (fun sc _ ↦ by
        split_ifs
        · exact le_rfl
        · exact hdist.nonneg sc)
      (Finset.mem_univ SetScore.s06)
    have hw : SetScore.s06.winner .A ≠ .A := by decide
    simpa [hw] using hsingle
  exact ⟨lt_of_lt_of_le hs60 hle_win, by linarith⟩

end NewtonKellerAndInvariance

section ServiceGameCounting

/-- Player serving the `(k + 1)`-st game (0-indexed game `k`) when `σ` serves first. -/
def serveAt (σ : Server) (k : ℕ) : Server := if Even k then σ else σ.other

/-- Unfolding formula for `Papers.arxiv_2605_04867.serveAt`. -/
lemma serveAt_def (σ : Server) (k : ℕ) :
    serveAt σ k = if Even k then σ else σ.other := rfl

lemma serveAt_eq_fst_iff (σ : Server) (k : ℕ) : serveAt σ k = σ ↔ Even k := by
  rw [serveAt]; split_ifs with h <;> simp [h, σ.other_ne]

lemma serveAt_eq_snd_iff (σ : Server) (k : ℕ) : serveAt σ k = σ.other ↔ ¬ Even k := by
  rw [serveAt]; split_ifs with h <;> simp [h, σ.ne_other]

private lemma card_fin_filter_even :
    ∀ n : ℕ, (Finset.univ.filter fun k : Fin n ↦ Even k.1).card = (n + 1) / 2 := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (Finset.univ.filter fun k : Fin (n + 1) ↦ Even k.1).card =
        (Finset.univ.filter fun k : Fin n ↦ Even k.1).card + (if Even n then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
    rw [hsplit, ih]
    rcases Nat.even_or_odd n with hn | hn
    · have hm : ∃ m, n = m + m := hn; obtain ⟨m, rfl⟩ := hm; simp only [hn, ↓reduceIte]; omega
    · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      have hm : ∃ m, n = 2 * m + 1 := hn; obtain ⟨m, rfl⟩ := hm; simp only [hne, ↓reduceIte]; omega

/-- In a sequence of `n` alternating games (or `n - 1` games plus a tiebreak) initiated by
`σ`, the first server `σ` serves `\lceil n/2 \rceil = (n + 1) / 2` times. -/
theorem card_serveAt_fst (σ : Server) (n : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ serveAt σ k.1 = σ).card = (n + 1) / 2 := by
  have hcongr : (Finset.univ.filter fun k : Fin n ↦ serveAt σ k.1 = σ) =
      Finset.univ.filter fun k : Fin n ↦ Even k.1 := by
    ext k; simp [serveAt_eq_fst_iff]
  rw [hcongr, card_fin_filter_even]

/-- In a sequence of `n` alternating games (or `n - 1` games plus a tiebreak) initiated by
`σ`, the receiver `σ.other` serves `\lfloor n/2 \rfloor = n / 2` times. -/
theorem card_serveAt_snd (σ : Server) (n : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ serveAt σ k.1 = σ.other).card = n / 2 := by
  have hpart : (Finset.univ.filter fun k : Fin n ↦ serveAt σ k.1 = σ).card +
      (Finset.univ.filter fun k : Fin n ↦ serveAt σ k.1 = σ.other).card = n := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n,
          ((if serveAt σ k.1 = σ then 1 else 0) + (if serveAt σ k.1 = σ.other then 1 else 0)) =
        ∑ _k : Fin n, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [serveAt_eq_fst_iff, serveAt_eq_snd_iff]; split_ifs <;> omega
    rw [h1]; simp
  rw [card_serveAt_fst] at hpart; omega

end ServiceGameCounting

end Papers.arxiv_2605_04867
