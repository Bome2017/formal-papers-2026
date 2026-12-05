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

public import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk

/-!
# Game-Level Tennis Point-to-Game Model and Monotonicity

This module formalizes the game-level point-to-game probability model in tennis under constant
independent point win probabilities, bridging the deuce subgame directly to the nearest-neighbor
integer random walk `TauCeti.Probability.integerWalk`, establishing the Newton–Keller closed-form
game win probability formula, and proving its strict monotonicity and complementarity properties
on `(0, 1)` and `[0, 1]`.

## Main declarations

* `Papers.arxiv_2605_04867.deuceWinProb`, `Papers.arxiv_2605_04867.deuceWinProb_def`,
  `Papers.arxiv_2605_04867.one_sub_two_mul_self_pos`,
  `Papers.arxiv_2605_04867.deuceWinProb_one_sub`,
  `Papers.arxiv_2605_04867.deuceWinProb_zero`, `Papers.arxiv_2605_04867.deuceWinProb_one`,
  `Papers.arxiv_2605_04867.deuceWinProb_mem_Icc`,
  `Papers.arxiv_2605_04867.deuceWinProb_mem_Ioo`: deuce win probability `x² / (1 - 2x(1 - x))`,
  positivity of its denominator on `ℝ`, complementarity `x ↦ 1 - x`, and `[0, 1]`/`(0, 1)` range
  bounds.
* `Papers.arxiv_2605_04867.integerWalk_hitBeforeProb_deuce`: exact bridge identifying the hitting
  probability `hitBeforeProb {2} {-2} 0` of `TauCeti.Probability.integerWalk p` with
  `deuceWinProb (p : ℝ)` for `0 < (p : ℝ) < 1`.
* `Papers.arxiv_2605_04867.gamePointDP`, `Papers.arxiv_2605_04867.gamePointDP_def`,
  `Papers.arxiv_2605_04867.gamePointDP_of_four_le`,
  `Papers.arxiv_2605_04867.gamePointDP_of_lt_four_of_four_le`,
  `Papers.arxiv_2605_04867.gamePointDP_three_three`, `Papers.arxiv_2605_04867.gamePointDP_step`,
  `Papers.arxiv_2605_04867.gamePointDP_mem_Icc`, `Papers.arxiv_2605_04867.gamePointDP_mem_Ioo`:
  point-by-point game Markov dynamic program from score `(a, b)` with deuce boundary value
  `deuceWinProb x`.
* `Papers.arxiv_2605_04867.gameWinProb`, `Papers.arxiv_2605_04867.gameWinProb_def`,
  `Papers.arxiv_2605_04867.gamePointDP_zero_zero_eq_gameWinProb`,
  `Papers.arxiv_2605_04867.gameWinProb_zero`, `Papers.arxiv_2605_04867.gameWinProb_one`,
  `Papers.arxiv_2605_04867.gameWinProb_one_sub`, `Papers.arxiv_2605_04867.gameWinProb_mem_Icc`,
  `Papers.arxiv_2605_04867.gameWinProb_mem_Ioo`: closed-form game win probability formula, its
  equivalence with `gamePointDP x 0 0`, symmetry under `x ↦ 1 - x`, and range bounds.
* `Papers.arxiv_2605_04867.gameWinProbDeriv`, `Papers.arxiv_2605_04867.gameWinProbDeriv_def`,
  `Papers.arxiv_2605_04867.hasDerivAt_gameWinProb`,
  `Papers.arxiv_2605_04867.gameWinProbDeriv_pos`: explicit derivative of `gameWinProb` and its
  strict positivity on `(0, 1)`.
* `Papers.arxiv_2605_04867.strictMonoOn_gameWinProb_Ioo`,
  `Papers.arxiv_2605_04867.strictMonoOn_gameWinProb_Icc`,
  `Papers.arxiv_2605_04867.gameWinProb_gt_iff`,
  `Papers.arxiv_2605_04867.gameWinProb_gt_iff_of_mem_Icc`: strict monotonicity of `gameWinProb`
  on `(0, 1)` and `[0, 1]` and the point-to-game order equivalence.
* `Papers.arxiv_2605_04867.one_lt_gameWinProb_add`,
  `Papers.arxiv_2605_04867.one_lt_gameWinProb_add_of_mem_Icc`: implication from `1 < pa + pb` to
  `1 < gameWinProb pa + gameWinProb pb` on `(0, 1)` and `[0, 1]`.

## Source correspondence

`main_2.tex`, Section 1 (lines 83–135):
* Equation (1) (`\eqref{eqn:gameprob}`, Newton–Keller equation 5, lines 86–90):
  `Papers.arxiv_2605_04867.deuceWinProb`,
  `Papers.arxiv_2605_04867.integerWalk_hitBeforeProb_deuce`,
  `Papers.arxiv_2605_04867.gamePointDP`,
  `Papers.arxiv_2605_04867.gamePointDP_zero_zero_eq_gameWinProb`,
  `Papers.arxiv_2605_04867.gameWinProb`.
* Lemma 1.1 (`\label{lem:G-monotone}`, lines 103–121):
  `Papers.arxiv_2605_04867.gameWinProbDeriv`, `Papers.arxiv_2605_04867.hasDerivAt_gameWinProb`,
  `Papers.arxiv_2605_04867.gameWinProbDeriv_pos`,
  `Papers.arxiv_2605_04867.strictMonoOn_gameWinProb_Ioo`,
  `Papers.arxiv_2605_04867.strictMonoOn_gameWinProb_Icc`,
  `Papers.arxiv_2605_04867.gameWinProb_gt_iff`,
  `Papers.arxiv_2605_04867.gameWinProb_gt_iff_of_mem_Icc`.
* Corollary 1.2 (lines 123–134):
  `Papers.arxiv_2605_04867.gameWinProb_one_sub`,
  `Papers.arxiv_2605_04867.one_lt_gameWinProb_add`,
  `Papers.arxiv_2605_04867.one_lt_gameWinProb_add_of_mem_Icc`.
-/

@[expose] public section

namespace Papers.arxiv_2605_04867

section DeuceSubgame

/-- Deuce win probability `x ^ 2 / (1 - 2 * x * (1 - x))` for a server with constant point win
probability `x`. -/
noncomputable def deuceWinProb (x : ℝ) : ℝ :=
  x ^ 2 / (1 - 2 * x * (1 - x))

/-- Unfolding identity for `deuceWinProb`. -/
theorem deuceWinProb_def (x : ℝ) :
    deuceWinProb x = x ^ 2 / (1 - 2 * x * (1 - x)) := rfl

/-- The deuce denominator `1 - 2 * x * (1 - x)` is strictly positive for all `x : ℝ`. -/
theorem one_sub_two_mul_self_pos (x : ℝ) : 0 < 1 - 2 * x * (1 - x) := by
  rw [show 1 - 2 * x * (1 - x) = 2 * (x - 1 / 2) ^ 2 + 1 / 2 by ring]
  positivity

/-- Complementarity of `deuceWinProb` under `x ↦ 1 - x`. -/
theorem deuceWinProb_one_sub (x : ℝ) :
    deuceWinProb (1 - x) = 1 - deuceWinProb x := by
  rw [deuceWinProb_def, deuceWinProb_def,
    show 1 - 2 * (1 - x) * (1 - (1 - x)) = 1 - 2 * x * (1 - x) by ring,
    eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (one_sub_two_mul_self_pos x).ne']
  ring

/-- Evaluation of `deuceWinProb` at `0`. -/
@[simp, grind =]
theorem deuceWinProb_zero : deuceWinProb 0 = 0 := by
  rw [deuceWinProb_def]
  norm_num

/-- Evaluation of `deuceWinProb` at `1`. -/
@[simp, grind =]
theorem deuceWinProb_one : deuceWinProb 1 = 1 := by
  rw [deuceWinProb_def]
  norm_num

/-- Range bound showing `deuceWinProb x ∈ Set.Icc 0 1` whenever `x ∈ Set.Icc 0 1`. -/
theorem deuceWinProb_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    deuceWinProb x ∈ Set.Icc 0 1 := by
  have h0 : 0 ≤ deuceWinProb x := by
    rw [deuceWinProb_def]
    exact div_nonneg (pow_nonneg hx.1 2) (one_sub_two_mul_self_pos x).le
  have h1 : deuceWinProb x ≤ 1 := by
    have hcomp : 0 ≤ deuceWinProb (1 - x) := by
      rw [deuceWinProb_def]
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) 2)
        (one_sub_two_mul_self_pos (1 - x)).le
    linarith [deuceWinProb_one_sub x]
  exact ⟨h0, h1⟩

/-- Strict range bound showing `deuceWinProb x ∈ Set.Ioo 0 1` whenever `x ∈ Set.Ioo 0 1`. -/
theorem deuceWinProb_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deuceWinProb x ∈ Set.Ioo 0 1 := by
  have h0 : 0 < deuceWinProb x := by
    rw [deuceWinProb_def]
    exact div_pos (pow_pos hx.1 2) (one_sub_two_mul_self_pos x)
  have h1 : deuceWinProb x < 1 := by
    have hcomp : 0 < deuceWinProb (1 - x) := by
      rw [deuceWinProb_def]
      exact div_pos (pow_pos (sub_pos.mpr hx.2) 2) (one_sub_two_mul_self_pos (1 - x))
    linarith [deuceWinProb_one_sub x]
  exact ⟨h0, h1⟩

/-- Bridge between the deuce subgame and the nearest-neighbor integer random walk: for any
`p : unitInterval` with `0 < (p : ℝ) < 1`, the probability that `TauCeti.Probability.integerWalk p`
started at `0` hits `2` before `-2` equals `deuceWinProb (p : ℝ)`. -/
theorem integerWalk_hitBeforeProb_deuce {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    (TauCeti.Probability.integerWalk p).hitBeforeProb {(2 : ℤ)} {(-2 : ℤ)} 0 =
      deuceWinProb (p : ℝ) := by
  by_cases hp : (p : ℝ) = 1 / 2
  · rw [TauCeti.Probability.integerWalk_hitBeforeProb_right_of_eq_half hp
        (by omega) (by omega) (by omega), hp, deuceWinProb_def]
    norm_num
  · rw [TauCeti.Probability.integerWalk_hitBeforeProb_right_of_ne_half hp0 hp1 hp
        (by omega) (by omega) (by omega), deuceWinProb_def]
    rw [show (0 - (-2) : ℤ) = ((2 : ℕ) : ℤ) by omega,
      show (2 - (-2) : ℤ) = ((4 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
    have hρ_nonneg : 0 ≤ (1 - (p : ℝ)) / p :=
      div_nonneg (sub_nonneg.mpr hp1.le) hp0.le
    have hρ_ne_one : (1 - (p : ℝ)) / p ≠ 1 := fun h ↦ by
      rw [div_eq_one_iff_eq hp0.ne'] at h
      exact hp (by linarith)
    have hden4 : 1 - ((1 - (p : ℝ)) / p) ^ 4 ≠ 0 := by
      rw [sub_ne_zero]
      intro hpow
      exact hρ_ne_one ((pow_eq_one_iff_of_nonneg hρ_nonneg (by decide)).mp hpow.symm)
    rw [div_eq_div_iff hden4 (one_sub_two_mul_self_pos (p : ℝ)).ne']
    have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
    field_simp [hp_ne]
    ring

end DeuceSubgame

section GamePointDP

/-- Point-by-point Markov dynamic program giving the server's game win probability from score
`(a, b)` when each point is won independently with probability `x`, reducing to `deuceWinProb x`
at `(3, 3)`. -/
noncomputable def gamePointDP (x : ℝ) (a b : ℕ) : ℝ :=
  if 4 ≤ a then 1
  else if 4 ≤ b then 0
  else if a = 3 ∧ b = 3 then deuceWinProb x
  else x * gamePointDP x (a + 1) b + (1 - x) * gamePointDP x a (b + 1)
termination_by 7 - (a + b)
decreasing_by all_goals omega

/-- Unfolding identity for `gamePointDP`. -/
theorem gamePointDP_def (x : ℝ) (a b : ℕ) :
    gamePointDP x a b =
      if 4 ≤ a then 1
      else if 4 ≤ b then 0
      else if a = 3 ∧ b = 3 then deuceWinProb x
      else x * gamePointDP x (a + 1) b + (1 - x) * gamePointDP x a (b + 1) := by
  rw [gamePointDP]

/-- Server victory value of `gamePointDP` when `4 ≤ a`. -/
@[simp, grind =]
theorem gamePointDP_of_four_le (x : ℝ) {a b : ℕ} (ha : 4 ≤ a) :
    gamePointDP x a b = 1 := by
  rw [gamePointDP_def, ite_eq_left ha]

/-- Returner victory value of `gamePointDP` when `a < 4` and `4 ≤ b`. -/
@[simp, grind =]
theorem gamePointDP_of_lt_four_of_four_le (x : ℝ) {a b : ℕ} (ha : a < 4) (hb : 4 ≤ b) :
    gamePointDP x a b = 0 := by
  rw [gamePointDP_def, ite_eq_right (Nat.not_le.mpr ha), ite_eq_left hb]

/-- Deuce boundary value of `gamePointDP` at `(3, 3)`. -/
@[simp, grind =]
theorem gamePointDP_three_three (x : ℝ) :
    gamePointDP x 3 3 = deuceWinProb x := by
  rw [gamePointDP_def]
  simp

/-- One-point Bellman recurrence for `gamePointDP` away from terminal and deuce states. -/
theorem gamePointDP_step (x : ℝ) {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (hab : ¬ (a = 3 ∧ b = 3)) :
    gamePointDP x a b =
      x * gamePointDP x (a + 1) b + (1 - x) * gamePointDP x a (b + 1) := by
  rw [gamePointDP_def, ite_eq_right (Nat.not_le.mpr ha), ite_eq_right (Nat.not_le.mpr hb),
    ite_eq_right hab]

private lemma convex_comb_mem_Icc {x u v : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    x * u + (1 - x) * v ∈ Set.Icc 0 1 := by
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  refine ⟨add_nonneg (mul_nonneg hx.1 hu.1) (mul_nonneg hx1 hv.1), ?_⟩
  have hle1 : x * u ≤ x * 1 := mul_le_mul_of_nonneg_left hu.2 hx.1
  have hle2 : (1 - x) * v ≤ (1 - x) * 1 := mul_le_mul_of_nonneg_left hv.2 hx1
  linarith

private lemma convex_comb_mem_Ioo_of_left {x u v : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Icc 0 1) :
    x * u + (1 - x) * v ∈ Set.Ioo 0 1 := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  refine ⟨by nlinarith [hx.1, hu.1, hx1, hv.1], ?_⟩
  have h1 : 0 < x * (1 - u) := mul_pos hx.1 (sub_pos.mpr hu.2)
  have h2 : 0 ≤ (1 - x) * (1 - v) := mul_nonneg hx1.le (sub_nonneg.mpr hv.2)
  linarith

private lemma convex_comb_mem_Ioo_of_right {x u v : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Ioo 0 1) :
    x * u + (1 - x) * v ∈ Set.Ioo 0 1 := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  refine ⟨by nlinarith [hx.1, hu.1, hx1, hv.1], ?_⟩
  have h1 : 0 ≤ x * (1 - u) := mul_nonneg hx.1.le (sub_nonneg.mpr hu.2)
  have h2 : 0 < (1 - x) * (1 - v) := mul_pos hx1 (sub_pos.mpr hv.2)
  linarith

/-- Range bound showing `gamePointDP x a b ∈ Set.Icc 0 1` for all `x ∈ Set.Icc 0 1` and all
scores `(a, b)`. -/
theorem gamePointDP_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) (a b : ℕ) :
    gamePointDP x a b ∈ Set.Icc 0 1 := by
  suffices h : ∀ k a b : ℕ, 7 - (a + b) = k → gamePointDP x a b ∈ Set.Icc 0 1 from
    h (7 - (a + b)) a b rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b hk
    by_cases ha : 4 ≤ a
    · rw [gamePointDP_of_four_le x ha]
      exact ⟨zero_le_one, le_rfl⟩
    · by_cases hb : 4 ≤ b
      · rw [gamePointDP_of_lt_four_of_four_le x (Nat.lt_of_not_ge ha) hb]
        exact ⟨le_rfl, zero_le_one⟩
      · by_cases hab : a = 3 ∧ b = 3
        · rw [hab.1, hab.2, gamePointDP_three_three]
          exact deuceWinProb_mem_Icc hx
        · have ha_lt : a < 4 := Nat.lt_of_not_ge ha
          have hb_lt : b < 4 := Nat.lt_of_not_ge hb
          rw [gamePointDP_step x ha_lt hb_lt hab]
          refine convex_comb_mem_Icc hx
            (ih (7 - (a + 1 + b)) (by omega) (a + 1) b rfl)
            (ih (7 - (a + (b + 1))) (by omega) a (b + 1) rfl)

/-- Strict range bound showing `gamePointDP x a b ∈ Set.Ioo 0 1` whenever `x ∈ Set.Ioo 0 1`,
`a ≤ 3`, and `b ≤ 3`. -/
theorem gamePointDP_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {a b : ℕ} (ha : a ≤ 3)
    (hb : b ≤ 3) :
    gamePointDP x a b ∈ Set.Ioo 0 1 := by
  suffices h : ∀ k a b : ℕ, 7 - (a + b) = k → a ≤ 3 → b ≤ 3 →
      gamePointDP x a b ∈ Set.Ioo 0 1 from
    h (7 - (a + b)) a b rfl ha hb
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b hk ha3 hb3
    by_cases hab : a = 3 ∧ b = 3
    · rw [hab.1, hab.2, gamePointDP_three_three]
      exact deuceWinProb_mem_Ioo hx
    · rw [gamePointDP_step x (by omega) (by omega) hab]
      have hxIcc : x ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hx
      by_cases ha_lt : a + 1 ≤ 3
      · exact convex_comb_mem_Ioo_of_left hx
          (ih (7 - (a + 1 + b)) (by omega) (a + 1) b rfl ha_lt hb3)
          (gamePointDP_mem_Icc hxIcc a (b + 1))
      · have hb_lt : b + 1 ≤ 3 := by omega
        exact convex_comb_mem_Ioo_of_right hx
          (gamePointDP_mem_Icc hxIcc (a + 1) b)
          (ih (7 - (a + (b + 1))) (by omega) a (b + 1) rfl ha3 hb_lt)

end GamePointDP

section GameWinProb

/-- Closed-form probability that the server wins a single tennis game when winning each point
independently with probability `x`. -/
noncomputable def gameWinProb (x : ℝ) : ℝ :=
  x ^ 4 * (15 - 4 * x - 10 * x ^ 2 / (1 - 2 * x * (1 - x)))

/-- Unfolding identity for `gameWinProb`. -/
theorem gameWinProb_def (x : ℝ) :
    gameWinProb x = x ^ 4 * (15 - 4 * x - 10 * x ^ 2 / (1 - 2 * x * (1 - x))) := rfl

/-- Exact equivalence between the start-of-game Markov dynamic program `gamePointDP x 0 0` and the
closed-form expression `gameWinProb x`. -/
theorem gamePointDP_zero_zero_eq_gameWinProb (x : ℝ) :
    gamePointDP x 0 0 = gameWinProb x := by
  have h32 : gamePointDP x 3 2 = x + (1 - x) * deuceWinProb x := by
    rw [gamePointDP_step x (by omega) (by omega) (by omega),
      gamePointDP_of_four_le x (by omega), gamePointDP_three_three]
    ring
  have h23 : gamePointDP x 2 3 = x * deuceWinProb x := by
    rw [gamePointDP_step x (by omega) (by omega) (by omega), gamePointDP_three_three,
      gamePointDP_of_lt_four_of_four_le x (a := 2) (b := 4) (by decide) (by decide)]
    ring
  have h31 : gamePointDP x 3 1 = x + (1 - x) * gamePointDP x 3 2 := by
    rw [gamePointDP_step x (by omega) (by omega) (by omega),
      gamePointDP_of_four_le x (by omega)]
    ring
  have h22 : gamePointDP x 2 2 = x * gamePointDP x 3 2 + (1 - x) * gamePointDP x 2 3 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h13 : gamePointDP x 1 3 = x * gamePointDP x 2 3 := by
    rw [gamePointDP_step x (by omega) (by omega) (by omega),
      gamePointDP_of_lt_four_of_four_le x (a := 1) (b := 4) (by decide) (by decide)]
    ring
  have h30 : gamePointDP x 3 0 = x + (1 - x) * gamePointDP x 3 1 := by
    rw [gamePointDP_step x (by omega) (by omega) (by omega),
      gamePointDP_of_four_le x (by omega)]
    ring
  have h21 : gamePointDP x 2 1 = x * gamePointDP x 3 1 + (1 - x) * gamePointDP x 2 2 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h12 : gamePointDP x 1 2 = x * gamePointDP x 2 2 + (1 - x) * gamePointDP x 1 3 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h03 : gamePointDP x 0 3 = x * gamePointDP x 1 3 := by
    rw [gamePointDP_step x (by omega) (by omega) (by omega),
      gamePointDP_of_lt_four_of_four_le x (a := 0) (b := 4) (by decide) (by decide)]
    ring
  have h20 : gamePointDP x 2 0 = x * gamePointDP x 3 0 + (1 - x) * gamePointDP x 2 1 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h11 : gamePointDP x 1 1 = x * gamePointDP x 2 1 + (1 - x) * gamePointDP x 1 2 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h02 : gamePointDP x 0 2 = x * gamePointDP x 1 2 + (1 - x) * gamePointDP x 0 3 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h10 : gamePointDP x 1 0 = x * gamePointDP x 2 0 + (1 - x) * gamePointDP x 1 1 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h01 : gamePointDP x 0 1 = x * gamePointDP x 1 1 + (1 - x) * gamePointDP x 0 2 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  have h00 : gamePointDP x 0 0 = x * gamePointDP x 1 0 + (1 - x) * gamePointDP x 0 1 :=
    gamePointDP_step x (by omega) (by omega) (by omega)
  rw [h00, h10, h01, h20, h11, h02, h30, h21, h12, h03, h31, h22, h13, h32, h23,
    deuceWinProb_def, gameWinProb_def]
  have hd : 1 - x * (1 - x) * 2 ≠ 0 := fun h ↦
    (one_sub_two_mul_self_pos x).ne' (by linarith)
  field_simp [hd]
  ring

/-- Evaluation of `gameWinProb` at `0`. -/
@[simp, grind =]
theorem gameWinProb_zero : gameWinProb 0 = 0 := by
  rw [gameWinProb_def]
  norm_num

/-- Evaluation of `gameWinProb` at `1`. -/
@[simp, grind =]
theorem gameWinProb_one : gameWinProb 1 = 1 := by
  rw [gameWinProb_def]
  norm_num

/-- Complementarity of `gameWinProb` under `x ↦ 1 - x`. -/
theorem gameWinProb_one_sub (x : ℝ) :
    gameWinProb (1 - x) = 1 - gameWinProb x := by
  rw [gameWinProb_def, gameWinProb_def,
    show 1 - 2 * (1 - x) * (1 - (1 - x)) = 1 - 2 * x * (1 - x) by ring]
  have hd : 1 - x * (1 - x) * 2 ≠ 0 := fun h ↦
    (one_sub_two_mul_self_pos x).ne' (by linarith)
  field_simp [hd]
  ring

/-- Range bound showing `gameWinProb x ∈ Set.Icc 0 1` whenever `x ∈ Set.Icc 0 1`. -/
theorem gameWinProb_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    gameWinProb x ∈ Set.Icc 0 1 := by
  rw [← gamePointDP_zero_zero_eq_gameWinProb]
  exact gamePointDP_mem_Icc hx 0 0

/-- Strict range bound showing `gameWinProb x ∈ Set.Ioo 0 1` whenever `x ∈ Set.Ioo 0 1`. -/
theorem gameWinProb_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    gameWinProb x ∈ Set.Ioo 0 1 := by
  rw [← gamePointDP_zero_zero_eq_gameWinProb]
  exact gamePointDP_mem_Ioo hx (by decide) (by decide)

end GameWinProb

section Monotonicity

/-- Explicit derivative of `gameWinProb` at `x : ℝ`. -/
noncomputable def gameWinProbDeriv (x : ℝ) : ℝ :=
  20 * x ^ 3 * (1 - x) ^ 3 * (3 + 4 * x * (x - 1)) / (2 * (x - 1) * x + 1) ^ 2

/-- Unfolding identity for `gameWinProbDeriv`. -/
theorem gameWinProbDeriv_def (x : ℝ) :
    gameWinProbDeriv x =
      20 * x ^ 3 * (1 - x) ^ 3 * (3 + 4 * x * (x - 1)) / (2 * (x - 1) * x + 1) ^ 2 := rfl

/-- Explicit derivative certificate for `gameWinProb` at every `x : ℝ`. -/
theorem hasDerivAt_gameWinProb (x : ℝ) :
    HasDerivAt gameWinProb (gameWinProbDeriv x) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have hden_pos : 0 < 1 - 2 * x * (1 - x) := one_sub_two_mul_self_pos x
  have hden_deriv :
      HasDerivAt (fun y : ℝ ↦ 1 - 2 * y * (1 - y))
        (-(2 * 1 * (1 - x) + 2 * x * (-1))) x := by
    refine ((hx.const_mul 2).mul (hx.const_sub 1)).const_sub 1
  have hnum_deriv : HasDerivAt (fun y : ℝ ↦ 10 * y ^ 2) (10 * (2 * x ^ 1)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (10 : ℝ)
  have hquot_deriv :
      HasDerivAt (fun y : ℝ ↦ 10 * y ^ 2 / (1 - 2 * y * (1 - y)))
        ((10 * (2 * x ^ 1) * (1 - 2 * x * (1 - x)) -
          10 * x ^ 2 * (-(2 * 1 * (1 - x) + 2 * x * (-1)))) /
          (1 - 2 * x * (1 - x)) ^ 2) x :=
    hnum_deriv.div hden_deriv hden_pos.ne'
  have hlin_deriv : HasDerivAt (fun y : ℝ ↦ 15 - 4 * y) (-4) x := by
    simpa using (hx.const_mul 4).const_sub (15 : ℝ)
  have hfac_deriv :
      HasDerivAt (fun y : ℝ ↦ 15 - 4 * y - 10 * y ^ 2 / (1 - 2 * y * (1 - y)))
        (-4 - (10 * (2 * x ^ 1) * (1 - 2 * x * (1 - x)) -
          10 * x ^ 2 * (-(2 * 1 * (1 - x) + 2 * x * (-1)))) /
          (1 - 2 * x * (1 - x)) ^ 2) x :=
    hlin_deriv.sub hquot_deriv
  have hpow4_deriv : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have hprod :
      HasDerivAt (fun y : ℝ ↦ y ^ 4 * (15 - 4 * y - 10 * y ^ 2 / (1 - 2 * y * (1 - y))))
        (4 * x ^ 3 * (15 - 4 * x - 10 * x ^ 2 / (1 - 2 * x * (1 - x))) +
          x ^ 4 * (-4 - (10 * (2 * x ^ 1) * (1 - 2 * x * (1 - x)) -
            10 * x ^ 2 * (-(2 * 1 * (1 - x) + 2 * x * (-1)))) /
            (1 - 2 * x * (1 - x)) ^ 2)) x :=
    hpow4_deriv.mul hfac_deriv
  have hprod' : HasDerivAt gameWinProb _ x := hprod
  convert hprod' using 1
  rw [gameWinProbDeriv_def, show 2 * (x - 1) * x + 1 = 1 - 2 * x * (1 - x) by ring]
  have hd : 1 - x * (1 - x) * 2 ≠ 0 := fun h ↦ hden_pos.ne' (by linarith)
  field_simp [hd]
  ring

/-- Strict positivity of `gameWinProbDeriv x` for `0 < x < 1`. -/
theorem gameWinProbDeriv_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < gameWinProbDeriv x := by
  rw [gameWinProbDeriv_def]
  have hx_sub : 0 < 1 - x := sub_pos.mpr hx1
  have hquad : 0 < 3 + 4 * x * (x - 1) := by
    rw [show 3 + 4 * x * (x - 1) = 4 * (x - 1 / 2) ^ 2 + 2 by ring]
    positivity
  have hden : 0 < (2 * (x - 1) * x + 1) ^ 2 := by
    rw [show 2 * (x - 1) * x + 1 = 1 - 2 * x * (1 - x) by ring]
    exact sq_pos_of_pos (one_sub_two_mul_self_pos x)
  positivity

/-- `gameWinProb` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_gameWinProb_Icc :
    StrictMonoOn gameWinProb (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (fun x _ ↦ (hasDerivAt_gameWinProb x).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_gameWinProb x).deriv]
  exact gameWinProbDeriv_pos hx.1 hx.2

/-- `gameWinProb` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_gameWinProb_Ioo :
    StrictMonoOn gameWinProb (Set.Ioo 0 1) :=
  strictMonoOn_gameWinProb_Icc.mono Set.Ioo_subset_Icc_self

/-- Order equivalence `gameWinProb pa > gameWinProb pb ↔ pa > pb` for `pa, pb ∈ (0, 1)`. -/
theorem gameWinProb_gt_iff {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) :
    gameWinProb pa > gameWinProb pb ↔ pa > pb :=
  strictMonoOn_gameWinProb_Ioo.lt_iff_lt hpb hpa

/-- Order equivalence `gameWinProb pa > gameWinProb pb ↔ pa > pb` for `pa, pb ∈ [0, 1]`. -/
theorem gameWinProb_gt_iff_of_mem_Icc {pa pb : ℝ} (hpa : pa ∈ Set.Icc 0 1)
    (hpb : pb ∈ Set.Icc 0 1) :
    gameWinProb pa > gameWinProb pb ↔ pa > pb :=
  strictMonoOn_gameWinProb_Icc.lt_iff_lt hpb hpa

/-- If `pa, pb ∈ (0, 1)` satisfy `1 < pa + pb`, then `1 < gameWinProb pa + gameWinProb pb`. -/
theorem one_lt_gameWinProb_add {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < pa + pb) :
    1 < gameWinProb pa + gameWinProb pb := by
  have h1pb : 1 - pb ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hpb.2, sub_lt_self 1 hpb.1⟩
  have hlt : gameWinProb (1 - pb) < gameWinProb pa :=
    strictMonoOn_gameWinProb_Ioo h1pb hpa (by linarith)
  rw [gameWinProb_one_sub] at hlt
  linarith

/-- If `pa, pb ∈ [0, 1]` satisfy `1 < pa + pb`, then `1 < gameWinProb pa + gameWinProb pb`. -/
theorem one_lt_gameWinProb_add_of_mem_Icc {pa pb : ℝ} (hpa : pa ∈ Set.Icc 0 1)
    (hpb : pb ∈ Set.Icc 0 1) (hsum : 1 < pa + pb) :
    1 < gameWinProb pa + gameWinProb pb := by
  have h1pb : 1 - pb ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hpb.2, sub_le_self 1 hpb.1⟩
  have hlt : gameWinProb (1 - pb) < gameWinProb pa :=
    strictMonoOn_gameWinProb_Icc h1pb hpa (by linarith)
  rw [gameWinProb_one_sub] at hlt
  linarith

end Monotonicity

end Papers.arxiv_2605_04867

end
