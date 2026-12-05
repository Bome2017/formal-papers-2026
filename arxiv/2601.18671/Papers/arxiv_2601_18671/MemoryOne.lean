module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Hong Duong,
   Christian Hilbe, "Adaptive dynamics of alternating Prisoner's Dilemma with memory N",
   arXiv:2601.18671v1, https://arxiv.org/abs/2601.18671. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18671.Setup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Memory-One Adaptive Dynamics and Equilibrium Classification

Formalization of the memory-one (`N = 1`) adaptive dynamics of the alternating Prisoner's Dilemma
under standard Lean axioms, following Section 3 (equations and equilibrium branches) of
Balabanova, Duong, and Hilbe (`arXiv:2601.18671v1`).

## Main declarations

* `memoryOneReducedDetMat`, `expectedPayoff_one_eq_reducedDet_div`: Column-reduced `4 × 4`
  determinant ratio representation of the memory-one expected payoff.
* `bcPayoffVector`, `bcDonationPayoffs`, `exists_donationPayoffs_bcPayoffVector`: Normalized
  `(B, C)` donation-game payoff vector `![B - C, -C, B, 0]` and Prisoner's Dilemma realization.
* `memoryOneDenom`, `memoryOneNumerators`, `memoryOneExplicitField`,
  `adaptiveDynamicsField_one_bcPayoffVector`: Closed-form rational adaptive dynamics vector field
  and strict sign bounds for the denominator factors on `(0, 1)^4`.
* `IsInteriorEquilibriumPlane`, `adaptiveDynamicsField_eq_zero_iff_plane`,
  `interiorEquilibriumWitness`: Analysis of all five equilibrium branches and characterization of
  the unique two-dimensional equilibrium plane intersecting `(0, 1)^4`.

## Source correspondence

* Section 3 (`main.tex`, lines 635–672, Eqs. (3.1)–(3.2)):
  `memoryOneReducedDetMat`, `payoffDetNum_one_det_eq_reduced`,
  `expectedPayoff_one_eq_reducedDet_div`.
* Section 3, Remark 3.1 (`main.tex`, lines 674–685, Eq. (3.3)):
  `bcPayoffVector`, `bcDonationPayoffs`, `exists_donationPayoffs_bcPayoffVector`.
* Section 3 (`main.tex`, lines 686–704, Eqs. (3.4)–(3.5)):
  `memoryOneDenom`, `memoryOneNumerators`, `memoryOneExplicitField`,
  `adaptiveDynamicsField_one_bcPayoffVector`.
* Section 3 (`main.tex`, lines 705–743, Eq. (3.6)):
  `IsInteriorEquilibriumPlane`, `memoryOneExplicitField_eq_zero_of_branch1`..`_branch5`,
  `adaptiveDynamicsField_eq_zero_iff_plane`.

Note on printed formulas in `main.tex`: in Section 3, Remark 3.1 (lines 678–682, Eq. (3.3)),
`b = -a + B, d = -a - C - B` give `P = -B ≠ 0` (`paperEq33_not_bcPayoffVector`), whereas
`b = -a + B - C, c = a + C, d = -a - C` realizes `(B - C, -C, B, 0)` with `b - d = B`; in
Section 3 (lines 691, 694, Eq. (3.4)), lowercase `b` is printed once in `\dot{p}_1` and once in
`\dot{p}_3` in place of `B`.
-/

public section

namespace Papers.arxiv_2601_18671

open scoped Matrix Polynomial

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i :=
  fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private lemma update_fin4_0 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 0 x = ![x, p 1, p 2, p 3] := by ext k; fin_cases k <;> rfl
private lemma update_fin4_1 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 1 x = ![p 0, x, p 2, p 3] := by ext k; fin_cases k <;> rfl
private lemma update_fin4_2 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 2 x = ![p 0, p 1, x, p 3] := by ext k; fin_cases k <;> rfl
private lemma update_fin4_3 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 3 x = ![p 0, p 1, p 2, x] := by ext k; fin_cases k <;> rfl

private lemma lastState_one_eq : lastState 1 = 3 := Fin.ext (val_lastState 1)

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num; ring

/-! ### Memory-1 reduced determinant payoff formula -/

/-- Column-reduced `4 × 4` matrix for the memory-one expected payoff determinant ratio, obtained by
adding column `0` of `\mathbf{M}_1(\mathbf{p}, \mathbf{q}) - \mathbf{I}` to column `1` and placing
`col4` in column `3`. -/
def memoryOneReducedDetMat (p q col4 : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![p 0 * q 0 - 1, p 0 - 1, (1 - p 0) * q 1, col4 0],
    ![p 1 * q 2, p 1 - 1, (1 - p 1) * q 3, col4 1],
    ![p 2 * q 0, p 2, (1 - p 2) * q 1 - 1, col4 2],
    ![p 3 * q 2, p 3, (1 - p 3) * q 3, col4 3]]
/-- Definitional expansion of `memoryOneReducedDetMat`. -/
theorem memoryOneReducedDetMat_def (p q col4 : Fin 4 → ℝ) :
    memoryOneReducedDetMat p q col4 = Matrix.of ![
      ![p 0 * q 0 - 1, p 0 - 1, (1 - p 0) * q 1, col4 0],
      ![p 1 * q 2, p 1 - 1, (1 - p 1) * q 3, col4 1],
      ![p 2 * q 0, p 2, (1 - p 2) * q 1 - 1, col4 2],
      ![p 3 * q 2, p 3, (1 - p 3) * q 3, col4 3]] := by rfl
/-- The fourth column of `memoryOneReducedDetMat p q col4` equals `col4`. -/
@[simp, grind =] theorem memoryOneReducedDetMat_col_three (p q col4 : Fin 4 → ℝ) (i : Fin 4) :
    memoryOneReducedDetMat p q col4 i 3 = col4 i := by fin_cases i <;> rfl

/-- Equality between the general memory-one numerator determinant and the column-reduced `4 × 4`
determinant. -/
theorem payoffDetNum_one_det_eq_reduced (p q f : Fin 4 → ℝ) :
    (payoffDetNum 1 p q f).det = (memoryOneReducedDetMat p q f).det := by
  rw [payoffDetNum_def, transitionMatrix_one, lastState_one_eq, det_fin_four, det_fin_four]
  simp only [memoryOneReducedDetMat, Matrix.updateCol_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring
/-- Equality between the general memory-one denominator determinant and the column-reduced `4 × 4`
determinant with ones in the last column. -/
theorem payoffDetDen_one_det_eq_reduced (p q : Fin 4 → ℝ) :
    (payoffDetDen 1 p q).det = (memoryOneReducedDetMat p q 1).det := by
  rw [payoffDetDen_def, payoffDetNum_one_det_eq_reduced]
/-- Nonvanishing of `(memoryOneReducedDetMat p q 1).det` on strictly stochastic strategies. -/
theorem memoryOneReducedDetMat_one_det_ne_zero {p q : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) (hq : IsStrictlyStochastic 1 q) :
    (memoryOneReducedDetMat p q 1).det ≠ 0 := by
  rw [← payoffDetDen_one_det_eq_reduced]; exact payoffDetDen_det_ne_zero Nat.one_pos hp hq
/-- Column-reduced `4 × 4` determinant ratio formula for the memory-one expected payoff. -/
theorem expectedPayoff_one_eq_reducedDet_div (p q f : Fin 4 → ℝ) :
    expectedPayoff 1 p q f =
      (memoryOneReducedDetMat p q f).det / (memoryOneReducedDetMat p q 1).det := by
  rw [expectedPayoff_eq_det_div_unconditional, payoffDetNum_one_det_eq_reduced,
    payoffDetDen_one_det_eq_reduced]

/-! ### Normalized `(B, C)` donation-game payoffs -/

/-- Normalized memory-one donation-game stage payoff vector `(B - C, -C, B, 0)`. -/
def bcPayoffVector (B C : ℝ) : Fin 4 → ℝ := ![B - C, -C, B, 0]
/-- Definitional expansion of `bcPayoffVector`. -/
theorem bcPayoffVector_def (B C : ℝ) : bcPayoffVector B C = ![B - C, -C, B, 0] := by rfl
/-- Entry `0` (`CC`) of `bcPayoffVector B C` is `B - C`. -/
@[simp, grind =] theorem bcPayoffVector_zero (B C : ℝ) : bcPayoffVector B C 0 = B - C := by rfl
/-- Entry `1` (`CD`) of `bcPayoffVector B C` is `-C`. -/
@[simp, grind =] theorem bcPayoffVector_one (B C : ℝ) : bcPayoffVector B C 1 = -C := by rfl
/-- Entry `2` (`DC`) of `bcPayoffVector B C` is `B`. -/
@[simp, grind =] theorem bcPayoffVector_two (B C : ℝ) : bcPayoffVector B C 2 = B := by rfl
/-- Entry `3` (`DD`) of `bcPayoffVector B C` is `0`. -/
@[simp, grind =] theorem bcPayoffVector_three (B C : ℝ) : bcPayoffVector B C 3 = 0 := by rfl

private lemma donationPayoffs_stage_eq (g : DonationPayoffs) :
    g.reward = g.a + g.b ∧ g.sucker = g.a + g.d ∧
      g.temptation = g.c + g.b ∧ g.punishment = g.c + g.d :=
  ⟨by rw [← g.roundPayoff_CC, g.roundPayoff_eq_own_add_opp, g.ownPayoff_C, g.oppPayoff_C],
   by rw [← g.roundPayoff_CD, g.roundPayoff_eq_own_add_opp, g.ownPayoff_C, g.oppPayoff_D],
   by rw [← g.roundPayoff_DC, g.roundPayoff_eq_own_add_opp, g.ownPayoff_D, g.oppPayoff_C],
   by rw [← g.roundPayoff_DD, g.roundPayoff_eq_own_add_opp, g.ownPayoff_D, g.oppPayoff_D]⟩

/-- Donation-game choice parameters `(a, -a + B - C, a + C, -a - C)` realizing stage payoffs
`(R, S, T, P) = (B - C, -C, B, 0)` with `c - a = C` and `b - d = B`. -/
def bcDonationPayoffs (a B C : ℝ) : DonationPayoffs := ⟨a, -a + B - C, a + C, -a - C⟩
/-- Definitional expansion of `bcDonationPayoffs`. -/
theorem bcDonationPayoffs_def (a B C : ℝ) :
    bcDonationPayoffs a B C = ⟨a, -a + B - C, a + C, -a - C⟩ := by rfl

/-- For any `a, B, C : ℝ` with `0 < C` and `C < B`, `bcDonationPayoffs a B C` satisfies the
donation-game Prisoner's Dilemma inequalities and induces `bcPayoffVector B C` at `N = 1`. -/
theorem exists_donationPayoffs_bcPayoffVector (a B C : ℝ) (hC : 0 < C) (hCB : C < B) :
    (bcDonationPayoffs a B C).IsPrisonersDilemma ∧
      stagePayoffVector (bcDonationPayoffs a B C).reward (bcDonationPayoffs a B C).sucker
        (bcDonationPayoffs a B C).temptation (bcDonationPayoffs a B C).punishment 1 =
      bcPayoffVector B C := by
  let g := bcDonationPayoffs a B C
  rcases donationPayoffs_stage_eq g with ⟨hR, hS, hT, hP⟩
  refine ⟨?_, ?_⟩
  · rw [DonationPayoffs.isPrisonersDilemma_iff]; dsimp [g, bcDonationPayoffs]
    constructor <;> linarith
  · rw [stagePayoffVector_one, bcPayoffVector_def, hR, hS, hT, hP]
    dsimp [g, bcDonationPayoffs]; funext i; fin_cases i <;> simp <;> ring

/-- Donation-game parameters `(a, -a + B, a + C, -a - C - B)` from the printed linear system. -/
def paperEq33Payoffs (a B C : ℝ) : DonationPayoffs := ⟨a, -a + B, a + C, -a - C - B⟩
/-- Definitional expansion of `paperEq33Payoffs`. -/
theorem paperEq33Payoffs_def (a B C : ℝ) :
    paperEq33Payoffs a B C = ⟨a, -a + B, a + C, -a - C - B⟩ := by rfl

/-- For `0 < C < B`, `paperEq33Payoffs a B C` satisfies `IsPrisonersDilemma` (`b - d = 2B + C`),
but has punishment payoff `P = -B ≠ 0` and hence differs from `bcPayoffVector B C`. -/
theorem paperEq33_not_bcPayoffVector (a B C : ℝ) (hC : 0 < C) (hCB : C < B) :
    (paperEq33Payoffs a B C).IsPrisonersDilemma ∧
      (paperEq33Payoffs a B C).punishment = -B ∧
      stagePayoffVector (paperEq33Payoffs a B C).reward (paperEq33Payoffs a B C).sucker
        (paperEq33Payoffs a B C).temptation (paperEq33Payoffs a B C).punishment 1 ≠
      bcPayoffVector B C := by
  let g := paperEq33Payoffs a B C
  rcases donationPayoffs_stage_eq g with ⟨_, _, _, hP⟩
  have hPval : g.punishment = -B := by rw [hP]; dsimp [g, paperEq33Payoffs]; ring
  refine ⟨?_, hPval, fun heq ↦ ?_⟩
  · rw [DonationPayoffs.isPrisonersDilemma_iff]; dsimp [g, paperEq33Payoffs]
    constructor <;> linarith
  · have h3 := congr_fun heq 3
    rw [stagePayoffVector_one, bcPayoffVector_three, hPval] at h3
    simp only [Matrix.cons_val] at h3; linarith

/-- Concrete witness `0 < C < B < 1` (`a = 0, B = 4/5, C = 1/5`) for `paperEq33_not_bcPayoffVector`.
-/
theorem paperEq33_counterexample :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 4 / 5 ∧ (4 / 5 : ℝ) < 1 ∧
      stagePayoffVector (paperEq33Payoffs 0 (4 / 5) (1 / 5)).reward
        (paperEq33Payoffs 0 (4 / 5) (1 / 5)).sucker
        (paperEq33Payoffs 0 (4 / 5) (1 / 5)).temptation
        (paperEq33Payoffs 0 (4 / 5) (1 / 5)).punishment 1 ≠ bcPayoffVector (4 / 5) (1 / 5) :=
  ⟨by norm_num, by norm_num, by norm_num,
    (paperEq33_not_bcPayoffVector 0 (4 / 5) (1 / 5) (by norm_num) (by norm_num)).2.2⟩

/-! ### Explicit rational adaptive dynamics ODE -/

/-- First polynomial factor `p_1 (p_2 - 1) - 2 p_2 p_3 + p_2 + p_3 p_4 - 1` of the denominator. -/
def memoryOneDenomFactor1 (p : Fin 4 → ℝ) : ℝ :=
  p 0 * (p 1 - 1) - 2 * p 1 * p 2 + p 1 + p 2 * p 3 - 1
/-- Second polynomial factor `p_1 (p_2 - 2 p_4 - 1) - p_2 + (p_3 + 2) p_4 + 1` of the denominator.
-/
def memoryOneDenomFactor2 (p : Fin 4 → ℝ) : ℝ :=
  p 0 * (p 1 - 2 * p 3 - 1) - p 1 + (p 2 + 2) * p 3 + 1
/-- Common polynomial denominator `A(p)` of the explicit memory-one adaptive dynamics ODEs. -/
def memoryOneDenom (p : Fin 4 → ℝ) : ℝ := memoryOneDenomFactor1 p * (memoryOneDenomFactor2 p) ^ 2
/-- Definitional expansion of `memoryOneDenomFactor1`. -/
theorem memoryOneDenomFactor1_def (p : Fin 4 → ℝ) :
    memoryOneDenomFactor1 p = p 0 * (p 1 - 1) - 2 * p 1 * p 2 + p 1 + p 2 * p 3 - 1 := by rfl
/-- Definitional expansion of `memoryOneDenomFactor2`. -/
theorem memoryOneDenomFactor2_def (p : Fin 4 → ℝ) :
    memoryOneDenomFactor2 p = p 0 * (p 1 - 2 * p 3 - 1) - p 1 + (p 2 + 2) * p 3 + 1 := by rfl
/-- Definitional expansion of `memoryOneDenom`. -/
theorem memoryOneDenom_def (p : Fin 4 → ℝ) :
    memoryOneDenom p = memoryOneDenomFactor1 p * (memoryOneDenomFactor2 p) ^ 2 := by rfl

/-- At equal strategies `q = p`, `(payoffDetDen 1 p p).det` factors into
`memoryOneDenomFactor1 p * memoryOneDenomFactor2 p`. -/
theorem payoffDetDen_one_self_det (p : Fin 4 → ℝ) :
    (payoffDetDen 1 p p).det = memoryOneDenomFactor1 p * memoryOneDenomFactor2 p := by
  rw [payoffDetDen_one_det_eq_reduced, det_fin_four]
  simp only [memoryOneReducedDetMat, memoryOneDenomFactor1, memoryOneDenomFactor2,
    Matrix.of_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
/-- Nonvanishing of `(payoffDetDen 1 p p).det` is equivalent to nonvanishing of `memoryOneDenom p`.
-/
theorem payoffDetDen_one_self_det_ne_zero_iff (p : Fin 4 → ℝ) :
    (payoffDetDen 1 p p).det ≠ 0 ↔ memoryOneDenom p ≠ 0 := by
  rw [payoffDetDen_one_self_det, memoryOneDenom_def, mul_ne_zero_iff, mul_ne_zero_iff,
    pow_ne_zero_iff (by decide : 2 ≠ 0)]
/-- Decomposition of `memoryOneDenomFactor1 p` as a negated sum of probability products. -/
theorem memoryOneDenomFactor1_eq_neg_sum (p : Fin 4 → ℝ) :
    memoryOneDenomFactor1 p =
      -(p 0 * (1 - p 1) + (1 - p 1) * (1 - p 2) + p 1 * p 2 + p 2 * (1 - p 3)) := by
  rw [memoryOneDenomFactor1_def]; ring
/-- Decomposition of `memoryOneDenomFactor2 p` as a positive sum of probability products. -/
theorem memoryOneDenomFactor2_eq_pos_sum (p : Fin 4 → ℝ) :
    memoryOneDenomFactor2 p = (1 - p 0) * (1 - p 1) + 2 * (1 - p 0) * p 3 + p 2 * p 3 := by
  rw [memoryOneDenomFactor2_def]; ring
/-- Strict negativity of `memoryOneDenomFactor1 p` for strictly stochastic `p ∈ (0, 1)^4`. -/
theorem memoryOneDenomFactor1_neg {p : Fin 4 → ℝ} (hp : IsStrictlyStochastic 1 p) :
    memoryOneDenomFactor1 p < 0 := by
  rw [isStrictlyStochastic_iff] at hp
  rw [memoryOneDenomFactor1_eq_neg_sum]; nlinarith [hp 0, hp 1, hp 2, hp 3]
/-- Strict positivity of `memoryOneDenomFactor2 p` for strictly stochastic `p ∈ (0, 1)^4`. -/
theorem memoryOneDenomFactor2_pos {p : Fin 4 → ℝ} (hp : IsStrictlyStochastic 1 p) :
    0 < memoryOneDenomFactor2 p := by
  rw [isStrictlyStochastic_iff] at hp
  rw [memoryOneDenomFactor2_eq_pos_sum]; nlinarith [hp 0, hp 1, hp 2, hp 3]
/-- Strict negativity of `memoryOneDenom p` for strictly stochastic `p ∈ (0, 1)^4`. -/
theorem memoryOneDenom_neg {p : Fin 4 → ℝ} (hp : IsStrictlyStochastic 1 p) :
    memoryOneDenom p < 0 :=
  mul_neg_of_neg_of_pos (memoryOneDenomFactor1_neg hp) (pow_pos (memoryOneDenomFactor2_pos hp) 2)
/-- Nonvanishing of `memoryOneDenom p` for strictly stochastic `p ∈ (0, 1)^4`. -/
theorem memoryOneDenom_ne_zero {p : Fin 4 → ℝ} (hp : IsStrictlyStochastic 1 p) :
    memoryOneDenom p ≠ 0 := (memoryOneDenom_neg hp).ne

/-- Shared polynomial bracket in components `0` and `2` of `memoryOneNumerators`. -/
def memoryOneBracket13 (B C : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  B * (p 1 - p 3) * (p 0 * (-p 3) + p 0 + p 1 * (p 2 - 1) - p 2 + p 3) + B * (p 1 - p 0) +
    C * (p 3 * (-2 * p 0 * p 1 + 2 * p 1 * p 2 + p 1 + 1) +
      (p 1 - 1) * (p 0 * p 1 - p 1 * p 2 - 1) + p 3 ^ 2 * (p 0 - p 2 - 1))
/-- Polynomial bracket in component `1` of `memoryOneNumerators`. -/
def memoryOneBracket2 (B C : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  B * (p 2 * (p 0 * p 1 - p 1 * p 2 - 1) + p 0 * p 3 * (p 2 - p 0) + p 3) +
    C * (p 0 ^ 2 * (p 1 - p 3 - 1) + p 0 * p 2 * (-2 * p 1 + 2 * p 3 + 1) +
      p 2 * (p 2 + 1) * (p 1 - p 3) - p 1 + p 3 + 1)
/-- Polynomial bracket in component `3` of `memoryOneNumerators`. -/
def memoryOneBracket4 (B C : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  B * ((p 0 ^ 2 - 1) * p 3 - p 0 * p 2 * (p 1 + p 3) + p 1 * p 2 ^ 2 + p 2) +
    C * (p 0 ^ 2 * (-p 1 + p 3 + 1) + p 0 * p 2 * (2 * p 1 - 2 * p 3 - 1) -
      p 2 * (p 2 + 1) * (p 1 - p 3) + p 1 - p 3 - 1)
/-- Definitional expansion of `memoryOneBracket13`. -/
theorem memoryOneBracket13_def (B C : ℝ) (p : Fin 4 → ℝ) :
    memoryOneBracket13 B C p =
      B * (p 1 - p 3) * (p 0 * (-p 3) + p 0 + p 1 * (p 2 - 1) - p 2 + p 3) + B * (p 1 - p 0) +
        C * (p 3 * (-2 * p 0 * p 1 + 2 * p 1 * p 2 + p 1 + 1) +
          (p 1 - 1) * (p 0 * p 1 - p 1 * p 2 - 1) + p 3 ^ 2 * (p 0 - p 2 - 1)) := by rfl
/-- Definitional expansion of `memoryOneBracket2`. -/
theorem memoryOneBracket2_def (B C : ℝ) (p : Fin 4 → ℝ) :
    memoryOneBracket2 B C p =
      B * (p 2 * (p 0 * p 1 - p 1 * p 2 - 1) + p 0 * p 3 * (p 2 - p 0) + p 3) +
        C * (p 0 ^ 2 * (p 1 - p 3 - 1) + p 0 * p 2 * (-2 * p 1 + 2 * p 3 + 1) +
          p 2 * (p 2 + 1) * (p 1 - p 3) - p 1 + p 3 + 1) := by rfl
/-- Definitional expansion of `memoryOneBracket4`. -/
theorem memoryOneBracket4_def (B C : ℝ) (p : Fin 4 → ℝ) :
    memoryOneBracket4 B C p =
      B * ((p 0 ^ 2 - 1) * p 3 - p 0 * p 2 * (p 1 + p 3) + p 1 * p 2 ^ 2 + p 2) +
        C * (p 0 ^ 2 * (-p 1 + p 3 + 1) + p 0 * p 2 * (2 * p 1 - 2 * p 3 - 1) -
          p 2 * (p 2 + 1) * (p 1 - p 3) + p 1 - p 3 - 1) := by rfl

/-- Polynomial numerators of the four components of the memory-one adaptive dynamics vector field
for normalized donation-game payoffs `bcPayoffVector B C`. -/
def memoryOneNumerators (B C : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 2 * p 3 * memoryOneBracket13 B C p, (1 - p 0) * p 3 * memoryOneBracket2 B C p,
    -(p 0 - 1) * p 3 * memoryOneBracket13 B C p, (1 - p 0) * (p 1 - 1) * memoryOneBracket4 B C p]
/-- Definitional expansion of `memoryOneNumerators`. -/
theorem memoryOneNumerators_def (B C : ℝ) (p : Fin 4 → ℝ) :
    memoryOneNumerators B C p =
      ![p 2 * p 3 * memoryOneBracket13 B C p, (1 - p 0) * p 3 * memoryOneBracket2 B C p,
        -(p 0 - 1) * p 3 * memoryOneBracket13 B C p,
        (1 - p 0) * (p 1 - 1) * memoryOneBracket4 B C p] := by rfl
/-- Explicit rational adaptive dynamics vector field for memory `N = 1` and `bcPayoffVector B C`. -/
noncomputable def memoryOneExplicitField (B C : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ memoryOneNumerators B C p i / memoryOneDenom p
/-- Definitional expansion of `memoryOneExplicitField`. -/
theorem memoryOneExplicitField_def (B C : ℝ) (p : Fin 4 → ℝ) :
    memoryOneExplicitField B C p = fun i ↦ memoryOneNumerators B C p i / memoryOneDenom p := by rfl
/-- Coordinate evaluation of `memoryOneExplicitField`. -/
@[simp, grind =] theorem memoryOneExplicitField_apply (B C : ℝ) (p : Fin 4 → ℝ) (i : Fin 4) :
    memoryOneExplicitField B C p i = memoryOneNumerators B C p i / memoryOneDenom p := by rfl

private lemma payoffDetNum_one_update_affine (p q f : Fin 4 → ℝ) (i : Fin 4) (x : ℝ) :
    (payoffDetNum 1 (Function.update p i x) q f).det =
      ((memoryOneReducedDetMat (Function.update p i 1) q f).det -
          (memoryOneReducedDetMat (Function.update p i 0) q f).det) * x +
        (memoryOneReducedDetMat (Function.update p i 0) q f).det := by
  rw [payoffDetNum_one_det_eq_reduced]
  change (memoryOneReducedDetMat (@Function.update (Fin 4) _ _ p i x) q f).det = _
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [update_fin4_0, det_fin_four, memoryOneReducedDetMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [update_fin4_1, det_fin_four, memoryOneReducedDetMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [update_fin4_2, det_fin_four, memoryOneReducedDetMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [update_fin4_3, det_fin_four, memoryOneReducedDetMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma deriv_payoffDetNum_one_update (p q f : Fin 4 → ℝ) (i : Fin 4) :
    deriv (fun x ↦ (payoffDetNum 1 (Function.update p i x) q f).det) (p i) =
      (memoryOneReducedDetMat (Function.update p i 1) q f).det -
        (memoryOneReducedDetMat (Function.update p i 0) q f).det := by
  let a := (memoryOneReducedDetMat (Function.update p i 1) q f).det -
    (memoryOneReducedDetMat (Function.update p i 0) q f).det
  let b := (memoryOneReducedDetMat (Function.update p i 0) q f).det
  have hfun : (fun x ↦ (payoffDetNum 1 (Function.update p i x) q f).det) = fun x ↦ a * x + b :=
    funext (payoffDetNum_one_update_affine p q f i)
  have hd : HasDerivAt (fun x ↦ a * x + b) (a * 1) (p i) :=
    ((hasDerivAt_id (p i)).const_mul a).add_const b
  rw [hfun, hd.deriv, mul_one]

private lemma deriv_payoffDetDen_one_update (p q : Fin 4 → ℝ) (i : Fin 4) :
    deriv (fun x ↦ (payoffDetDen 1 (Function.update p i x) q).det) (p i) =
      (memoryOneReducedDetMat (Function.update p i 1) q 1).det -
        (memoryOneReducedDetMat (Function.update p i 0) q 1).det := by
  simp_rw [payoffDetDen_def]; exact deriv_payoffDetNum_one_update p q 1 i

/-- Quotient-rule numerator polynomial for component `i` of the reduced memory-one field. -/
def reducedFieldNum (f p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ((memoryOneReducedDetMat (Function.update p i 1) p f).det -
      (memoryOneReducedDetMat (Function.update p i 0) p f).det) *
    (memoryOneReducedDetMat p p 1).det -
  (memoryOneReducedDetMat p p f).det *
    ((memoryOneReducedDetMat (Function.update p i 1) p 1).det -
      (memoryOneReducedDetMat (Function.update p i 0) p 1).det)
/-- Definitional expansion of `reducedFieldNum`. -/
theorem reducedFieldNum_def (f p : Fin 4 → ℝ) (i : Fin 4) :
    reducedFieldNum f p i =
      ((memoryOneReducedDetMat (Function.update p i 1) p f).det -
          (memoryOneReducedDetMat (Function.update p i 0) p f).det) *
        (memoryOneReducedDetMat p p 1).det -
      (memoryOneReducedDetMat p p f).det *
        ((memoryOneReducedDetMat (Function.update p i 1) p 1).det -
          (memoryOneReducedDetMat (Function.update p i 0) p 1).det) := by rfl

/-- Reduced determinant quotient representation of `adaptiveDynamicsField 1 f p i`. -/
theorem adaptiveDynamicsField_one_eq_reduced (f : Fin 4 → ℝ) {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) (i : Fin 4) :
    adaptiveDynamicsField 1 f p i =
      reducedFieldNum f p i / (memoryOneReducedDetMat p p 1).det ^ 2 := by
  rw [adaptiveDynamicsField_eq_quotient f i hdet, deriv_payoffDetNum_one_update,
    deriv_payoffDetDen_one_update, payoffDetNum_one_det_eq_reduced,
    payoffDetDen_one_det_eq_reduced, reducedFieldNum]

private lemma reducedFieldNum_bcPayoff_0 (B C : ℝ) (p : Fin 4 → ℝ) :
    reducedFieldNum (bcPayoffVector B C) p 0 =
      memoryOneNumerators B C p 0 * memoryOneDenomFactor1 p := by
  simp only [reducedFieldNum, update_fin4_0, det_fin_four, memoryOneReducedDetMat,
    Matrix.of_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [memoryOneNumerators, memoryOneBracket13, bcPayoffVector, memoryOneDenomFactor1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
private lemma reducedFieldNum_bcPayoff_1 (B C : ℝ) (p : Fin 4 → ℝ) :
    reducedFieldNum (bcPayoffVector B C) p 1 =
      memoryOneNumerators B C p 1 * memoryOneDenomFactor1 p := by
  simp only [reducedFieldNum, update_fin4_1, det_fin_four, memoryOneReducedDetMat,
    Matrix.of_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [memoryOneNumerators, memoryOneBracket2, bcPayoffVector, memoryOneDenomFactor1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
private lemma reducedFieldNum_bcPayoff_2 (B C : ℝ) (p : Fin 4 → ℝ) :
    reducedFieldNum (bcPayoffVector B C) p 2 =
      memoryOneNumerators B C p 2 * memoryOneDenomFactor1 p := by
  simp only [reducedFieldNum, update_fin4_2, det_fin_four, memoryOneReducedDetMat,
    Matrix.of_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [memoryOneNumerators, memoryOneBracket13, bcPayoffVector, memoryOneDenomFactor1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
private lemma reducedFieldNum_bcPayoff_3 (B C : ℝ) (p : Fin 4 → ℝ) :
    reducedFieldNum (bcPayoffVector B C) p 3 =
      memoryOneNumerators B C p 3 * memoryOneDenomFactor1 p := by
  simp only [reducedFieldNum, update_fin4_3, det_fin_four, memoryOneReducedDetMat,
    Matrix.of_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [memoryOneNumerators, memoryOneBracket4, bcPayoffVector, memoryOneDenomFactor1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact agreement between `adaptiveDynamicsField 1 (bcPayoffVector B C) p` and
`memoryOneExplicitField B C p` whenever `(payoffDetDen 1 p p).det ≠ 0`. -/
theorem adaptiveDynamicsField_one_bcPayoffVector (B C : ℝ) {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) :
    adaptiveDynamicsField 1 (bcPayoffVector B C) p = memoryOneExplicitField B C p := by
  have hfac : memoryOneDenomFactor1 p * memoryOneDenomFactor2 p ≠ 0 := by
    rwa [← payoffDetDen_one_self_det]
  have hf1 : memoryOneDenomFactor1 p ≠ 0 := left_ne_zero_of_mul hfac
  have hf2 : memoryOneDenomFactor2 p ≠ 0 := right_ne_zero_of_mul hfac
  have hden_eq : (memoryOneReducedDetMat p p 1).det =
      memoryOneDenomFactor1 p * memoryOneDenomFactor2 p := by
    rw [← payoffDetDen_one_det_eq_reduced, payoffDetDen_one_self_det]
  have hnum : ∀ i : Fin 4,
      reducedFieldNum (bcPayoffVector B C) p i =
        memoryOneNumerators B C p i * memoryOneDenomFactor1 p := fun i ↦ by
    fin_cases i
    · exact reducedFieldNum_bcPayoff_0 B C p
    · exact reducedFieldNum_bcPayoff_1 B C p
    · exact reducedFieldNum_bcPayoff_2 B C p
    · exact reducedFieldNum_bcPayoff_3 B C p
  funext i
  rw [adaptiveDynamicsField_one_eq_reduced _ hdet, memoryOneExplicitField_apply, hden_eq,
    memoryOneDenom_def, hnum i]
  field_simp [hf1, hf2]

/-- Closed-form rational adaptive dynamics formula on strictly stochastic strategies `p ∈ (0, 1)^4`.
-/
theorem adaptiveDynamicsField_one_bcPayoffVector_of_strictlyStochastic (B C : ℝ) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) :
    adaptiveDynamicsField 1 (bcPayoffVector B C) p = memoryOneExplicitField B C p :=
  adaptiveDynamicsField_one_bcPayoffVector B C (payoffDetDen_det_ne_zero Nat.one_pos hp hp)

/-! ### Equilibrium branches and unique interior equilibrium plane -/

/-- The two-dimensional affine plane of memory-one equilibria parametrized by `(p_2, p_4)`:
`p_1 = ((B - C) p_2 + C (p_4 + 1)) / B` and `p_3 = (C (1 - p_2) + p_4 (B + C)) / B`. -/
def IsInteriorEquilibriumPlane (B C : ℝ) (p : Fin 4 → ℝ) : Prop :=
  p 0 = ((B - C) * p 1 + C * (p 3 + 1)) / B ∧ p 2 = (C * (1 - p 1) + p 3 * (B + C)) / B
/-- Definitional expansion of `IsInteriorEquilibriumPlane`. -/
theorem isInteriorEquilibriumPlane_def (B C : ℝ) (p : Fin 4 → ℝ) :
    IsInteriorEquilibriumPlane B C p =
      (p 0 = ((B - C) * p 1 + C * (p 3 + 1)) / B ∧
        p 2 = (C * (1 - p 1) + p 3 * (B + C)) / B) := by rfl
/-- Coordinate characterization of `IsInteriorEquilibriumPlane`. -/
@[simp, grind =] theorem isInteriorEquilibriumPlane_iff (B C : ℝ) (p : Fin 4 → ℝ) :
    IsInteriorEquilibriumPlane B C p ↔
      p 0 = ((B - C) * p 1 + C * (p 3 + 1)) / B ∧
        p 2 = (C * (1 - p 1) + p 3 * (B + C)) / B := by rfl

/-- First boundary equilibrium branch (`p_1 = 1` with rational `p_3`) annihilates
`memoryOneNumerators` and `memoryOneExplicitField`. -/
theorem memoryOneExplicitField_eq_zero_of_branch1 {B C : ℝ} {p : Fin 4 → ℝ} (hp0 : p 0 = 1)
    (hden : B * (p 1 - 1) * (p 1 - p 3) - C * (-2 * p 1 * p 3 + (p 1 - 1) * p 1 + p 3 ^ 2) ≠ 0)
    (hp2 : p 2 = ((p 1 - 1) * (B - C) * (p 1 - p 3 - 1)) /
      (B * (p 1 - 1) * (p 1 - p 3) - C * (-2 * p 1 * p 3 + (p 1 - 1) * p 1 + p 3 ^ 2))) :
    memoryOneNumerators B C p = 0 ∧ memoryOneExplicitField B C p = 0 := by
  let D := B * (p 1 - 1) * (p 1 - p 3) - C * (-2 * p 1 * p 3 + (p 1 - 1) * p 1 + p 3 ^ 2)
  have hD : D ≠ 0 := hden
  have hq1 : memoryOneBracket13 B C p = 0 := by
    dsimp only [memoryOneBracket13]
    rw [hp0, show p 2 = ((p 1 - 1) * (B - C) * (p 1 - p 3 - 1)) / D from hp2]
    field_simp [hD]; ring
  have hnum : memoryOneNumerators B C p = 0 := by
    funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [memoryOneNumerators, hp0, hq1]
  exact ⟨hnum, funext fun i ↦ by simp [hnum]⟩

/-- On `IsInteriorEquilibriumPlane B C p` (`B ≠ 0`), all three numerator brackets vanish. -/
theorem memoryOneBrackets_eq_zero_of_plane {B C : ℝ} (hB : B ≠ 0) {p : Fin 4 → ℝ}
    (hplane : IsInteriorEquilibriumPlane B C p) :
    memoryOneBracket13 B C p = 0 ∧ memoryOneBracket2 B C p = 0 ∧ memoryOneBracket4 B C p = 0 := by
  rcases hplane with ⟨hp0, hp2⟩
  refine ⟨?_, ?_, ?_⟩ <;> {
    dsimp only [memoryOneBracket13, memoryOneBracket2, memoryOneBracket4]
    rw [hp0, hp2]; field_simp [hB]; ring
  }

/-- Second equilibrium branch (`IsInteriorEquilibriumPlane B C p`, `B ≠ 0`) annihilates
`memoryOneNumerators` and `memoryOneExplicitField`. -/
theorem memoryOneExplicitField_eq_zero_of_plane {B C : ℝ} (hB : B ≠ 0) {p : Fin 4 → ℝ}
    (hplane : IsInteriorEquilibriumPlane B C p) :
    memoryOneNumerators B C p = 0 ∧ memoryOneExplicitField B C p = 0 := by
  rcases memoryOneBrackets_eq_zero_of_plane hB hplane with ⟨hb13, hb2, hb4⟩
  have hnum : memoryOneNumerators B C p = 0 := by
    funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [memoryOneNumerators, hb13, hb2, hb4]
  exact ⟨hnum, funext fun i ↦ by simp [hnum]⟩

/-- Third boundary equilibrium branch (`p_4 = 0` with rational `p_2`) annihilates
`memoryOneNumerators` and `memoryOneExplicitField`. -/
theorem memoryOneExplicitField_eq_zero_of_branch3 {B C : ℝ} {p : Fin 4 → ℝ} (hp3 : p 3 = 0)
    (hden : B * p 2 * (p 0 - p 2) + C * ((p 0 - p 2) ^ 2 + p 2 - 1) ≠ 0)
    (hp1 : p 1 = (B * p 2 + C * (p 0 ^ 2 - p 0 * p 2 - 1)) /
      (B * p 2 * (p 0 - p 2) + C * ((p 0 - p 2) ^ 2 + p 2 - 1))) :
    memoryOneNumerators B C p = 0 ∧ memoryOneExplicitField B C p = 0 := by
  let D := B * p 2 * (p 0 - p 2) + C * ((p 0 - p 2) ^ 2 + p 2 - 1)
  have hD : D ≠ 0 := hden
  have hq4 : memoryOneBracket4 B C p = 0 := by
    dsimp only [memoryOneBracket4]
    rw [hp3, show p 1 = (B * p 2 + C * (p 0 ^ 2 - p 0 * p 2 - 1)) / D from hp1]
    field_simp [hD]; ring
  have hnum : memoryOneNumerators B C p = 0 := by
    funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [memoryOneNumerators, hp3, hq4]
  exact ⟨hnum, funext fun i ↦ by simp [hnum]⟩

/-- Fourth equilibrium branch (`p_1 = C p_4 / B + 1, p_2 = 1, p_3 = p_4 (B + C) / B`, `B ≠ 0`)
annihilates `memoryOneNumerators` and `memoryOneExplicitField`. -/
theorem memoryOneExplicitField_eq_zero_of_branch4 {B C : ℝ} (hB : B ≠ 0) {p : Fin 4 → ℝ}
    (hp0 : p 0 = C * p 3 / B + 1) (hp1 : p 1 = 1) (hp2 : p 2 = p 3 * (B + C) / B) :
    memoryOneNumerators B C p = 0 ∧ memoryOneExplicitField B C p = 0 := by
  have hnum : memoryOneNumerators B C p = 0 := by
    funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> {
      dsimp only [memoryOneNumerators, memoryOneBracket13, memoryOneBracket2, memoryOneBracket4,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hp0, hp1, hp2]; field_simp [hB]; ring
    }
  exact ⟨hnum, funext fun i ↦ by simp [hnum]⟩
/-- For `0 < B`, `0 < C`, and `0 < p 3`, the fourth equilibrium branch lies outside `[0, 1]^4`. -/
theorem not_isValidStrategy_of_branch4 {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {p : Fin 4 → ℝ}
    (hp0 : p 0 = C * p 3 / B + 1) (hp3 : 0 < p 3) : ¬ IsValidStrategy 1 p := by
  rw [isValidStrategy_iff]; intro hval; linarith [(hval 0).2, div_pos (mul_pos hC hp3) hB]

/-- Fifth equilibrium branch (`p_2 = C (p_1 - 1) / B + p_1, p_3 = 0, p_4 = C (p_1 - 1) / B`,
`B ≠ 0`) annihilates `memoryOneNumerators` and `memoryOneExplicitField`. -/
theorem memoryOneExplicitField_eq_zero_of_branch5 {B C : ℝ} (hB : B ≠ 0) {p : Fin 4 → ℝ}
    (hp1 : p 1 = C * (p 0 - 1) / B + p 0) (hp2 : p 2 = 0) (hp3 : p 3 = C * (p 0 - 1) / B) :
    memoryOneNumerators B C p = 0 ∧ memoryOneExplicitField B C p = 0 := by
  have hnum : memoryOneNumerators B C p = 0 := by
    funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> {
      dsimp only [memoryOneNumerators, memoryOneBracket13, memoryOneBracket2, memoryOneBracket4,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hp1, hp2, hp3]; field_simp [hB]; ring
    }
  exact ⟨hnum, funext fun i ↦ by simp [hnum]⟩
/-- On `[0, 1]^4` (`0 < B, 0 < C`), the fifth equilibrium branch collapses to `![1, 1, 0, 0]`. -/
theorem branch5_eq_corner_of_isValidStrategy {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {p : Fin 4 → ℝ}
    (hp1 : p 1 = C * (p 0 - 1) / B + p 0) (hp2 : p 2 = 0) (hp3 : p 3 = C * (p 0 - 1) / B)
    (hval : IsValidStrategy 1 p) : p = ![1, 1, 0, 0] := by
  rw [isValidStrategy_iff] at hval
  have hp3_nonneg : 0 ≤ p 3 := (hval 3).1
  have hp0_ge : 1 ≤ p 0 := by
    rw [hp3, div_nonneg_iff] at hp3_nonneg
    rcases hp3_nonneg with ⟨hnum, _⟩ | ⟨_, hBneg⟩
    · nlinarith
    · linarith
  have hp0_eq : p 0 = 1 := le_antisymm (hval 0).2 hp0_ge
  funext i; fin_cases i <;> simp [hp0_eq, hp1, hp2, hp3]

/-- Complete classification of interior equilibria in `(0, 1)^4`: for `0 < C < B` and strictly
stochastic `p`, `adaptiveDynamicsField 1 (bcPayoffVector B C) p = 0` iff
`IsInteriorEquilibriumPlane B C p`. -/
theorem adaptiveDynamicsField_eq_zero_iff_plane {B C : ℝ} (hC : 0 < C) (hCB : C < B)
    {p : Fin 4 → ℝ} (hp : IsStrictlyStochastic 1 p) :
    adaptiveDynamicsField 1 (bcPayoffVector B C) p = 0 ↔ IsInteriorEquilibriumPlane B C p := by
  have hB : 0 < B := lt_trans hC hCB
  rw [adaptiveDynamicsField_one_bcPayoffVector_of_strictlyStochastic B C hp]
  refine ⟨fun hzero ↦ ?_, fun hplane ↦ (memoryOneExplicitField_eq_zero_of_plane hB.ne' hplane).2⟩
  have hden_ne : memoryOneDenom p ≠ 0 := memoryOneDenom_ne_zero hp
  have h0 := (div_eq_zero_iff.mp (congr_fun hzero 0)).resolve_right hden_ne
  have h1 := (div_eq_zero_iff.mp (congr_fun hzero 1)).resolve_right hden_ne
  have hp_b := hp; rw [isStrictlyStochastic_iff] at hp_b
  have hp0 := hp_b 0; have hp1 := hp_b 1; have hp2 := hp_b 2; have hp3 := hp_b 3
  have hq1 : memoryOneBracket13 B C p = 0 :=
    (mul_eq_zero.mp (h0 : p 2 * p 3 * memoryOneBracket13 B C p = 0)).resolve_left
      (mul_ne_zero hp2.1.ne' hp3.1.ne')
  have hq2 : memoryOneBracket2 B C p = 0 :=
    (mul_eq_zero.mp (h1 : (1 - p 0) * p 3 * memoryOneBracket2 B C p = 0)).resolve_left
      (mul_ne_zero (by linarith) hp3.1.ne')
  let L1 : ℝ := B * p 0 - ((B - C) * p 1 + C * (p 3 + 1))
  let L3 : ℝ := B * p 2 - (C * (1 - p 1) + p 3 * (B + C))
  let S0 : ℝ := C * (1 + p 3 - p 1) - B * (1 - p 1)
  let M1 : ℝ := C * (p 3 - p 1) - B * (1 - p 3)
  let M3 : ℝ := C * (p 1 - p 3) - B * p 1
  let A1 : ℝ := B * (p 1 - p 3) * (1 - p 3) - B + C * (-2 * p 1 * p 3 + (p 1 - 1) * p 1 + p 3 ^ 2)
  let A3 : ℝ := B * (p 1 - p 3) * (p 1 - 1) + C * (2 * p 1 * p 3 - (p 1 - 1) * p 1 - p 3 ^ 2)
  have hrel1 : B * p 3 * memoryOneBracket2 B C p =
      (L1 + S0) * memoryOneBracket13 B C p + (M1 * L1 + M3 * L3) * memoryOneDenomFactor2 p := by
    dsimp [memoryOneBracket13, memoryOneBracket2, L1, L3, S0, M1, M3, memoryOneDenomFactor2]; ring
  have hrel2 : B * memoryOneBracket13 B C p = A1 * L1 + A3 * L3 := by
    dsimp [memoryOneBracket13, L1, L3, A1, A3]; ring
  have hdet2 : M1 * A3 - M3 * A1 = -B * (B + C) * p 3 * (p 1 + (1 - p 3)) := by
    dsimp [M1, M3, A1, A3]; ring
  have hML : M1 * L1 + M3 * L3 = 0 :=
    (mul_eq_zero.mp (by linear_combination -hrel1 + B * p 3 * hq2 - (L1 + S0) * hq1 :
      (M1 * L1 + M3 * L3) * memoryOneDenomFactor2 p = 0)).resolve_right
      (memoryOneDenomFactor2_pos hp).ne'
  have hAL : A1 * L1 + A3 * L3 = 0 := by rw [← hrel2, hq1, mul_zero]
  have hdet2_neg : M1 * A3 - M3 * A1 < 0 := by
    rw [hdet2]
    linarith [mul_pos (mul_pos (mul_pos hB (show 0 < B + C by linarith)) hp3.1)
      (show 0 < p 1 + (1 - p 3) by linarith)]
  have hL1 : L1 = 0 :=
    (mul_eq_zero.mp (by linear_combination A3 * hML - M3 * hAL :
      (M1 * A3 - M3 * A1) * L1 = 0)).resolve_left hdet2_neg.ne
  have hL3 : L3 = 0 :=
    (mul_eq_zero.mp (by linear_combination M1 * hAL - A1 * hML :
      (M1 * A3 - M3 * A1) * L3 = 0)).resolve_left hdet2_neg.ne
  rw [isInteriorEquilibriumPlane_iff]
  exact ⟨by rw [eq_div_iff hB.ne']; dsimp [L1] at hL1; linarith,
    by rw [eq_div_iff hB.ne']; dsimp [L3] at hL3; linarith⟩

/-- Explicit strictly stochastic equilibrium witness on `IsInteriorEquilibriumPlane B C` for any
`0 < C < B`, with `p_2 = 1 / 2` and `p_4 = (B - C) / (4 (B + C))`. -/
noncomputable def interiorEquilibriumWitness (B C : ℝ) : Fin 4 → ℝ :=
  let p1 := (1 : ℝ) / 2; let p3 := (B - C) / (4 * (B + C))
  ![((B - C) * p1 + C * (p3 + 1)) / B, p1, (C * (1 - p1) + p3 * (B + C)) / B, p3]
/-- Definitional expansion of `interiorEquilibriumWitness`. -/
theorem interiorEquilibriumWitness_def (B C : ℝ) :
    interiorEquilibriumWitness B C =
      ![((B - C) * (1 / 2) + C * ((B - C) / (4 * (B + C)) + 1)) / B, 1 / 2,
        (C * (1 - 1 / 2) + (B - C) / (4 * (B + C)) * (B + C)) / B,
        (B - C) / (4 * (B + C))] := by rfl

/-- For every `0 < C < B`, `interiorEquilibriumWitness B C` is strictly stochastic, lies on
`IsInteriorEquilibriumPlane B C`, and is a rest point of `adaptiveDynamicsField`. -/
theorem interiorEquilibriumWitness_strictlyStochastic_and_plane {B C : ℝ} (hC : 0 < C)
    (hCB : C < B) :
    IsStrictlyStochastic 1 (interiorEquilibriumWitness B C) ∧
      IsInteriorEquilibriumPlane B C (interiorEquilibriumWitness B C) ∧
      adaptiveDynamicsField 1 (bcPayoffVector B C) (interiorEquilibriumWitness B C) = 0 := by
  have hB : 0 < B := lt_trans hC hCB
  have hBC : 0 < B + C := by linarith
  have hsub : 0 < B - C := by linarith
  have h2BC : 0 < 2 * B + C := by linarith
  have h4BC : 0 < 4 * (B + C) := by positivity
  have hstoch : IsStrictlyStochastic 1 (interiorEquilibriumWitness B C) := by
    rw [isStrictlyStochastic_iff]; refine forall_fin4 ?_ ?_ ?_ ?_
    · dsimp only [interiorEquilibriumWitness, Matrix.cons_val_zero]
      refine ⟨div_pos (by positivity) hB, (div_lt_one hB).mpr ?_⟩
      have hdiff : B - ((B - C) * (1 / 2) + C * ((B - C) / (4 * (B + C)) + 1)) =
          (B - C) * (2 * B + C) / (4 * (B + C)) := by field_simp [hBC.ne']; ring
      linarith [div_pos (mul_pos hsub h2BC) h4BC]
    · dsimp only [interiorEquilibriumWitness, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
    · dsimp only [interiorEquilibriumWitness, Matrix.cons_val]
      refine ⟨div_pos (by positivity) hB, (div_lt_one hB).mpr ?_⟩
      have hsimp : C * (1 - 1 / 2) + (B - C) / (4 * (B + C)) * (B + C) = (B + C) / 4 := by
        field_simp [hBC.ne']; ring
      linarith
    · dsimp only [interiorEquilibriumWitness, Matrix.cons_val]
      exact ⟨div_pos hsub h4BC, (div_lt_one h4BC).mpr (by linarith)⟩
  have hplane : IsInteriorEquilibriumPlane B C (interiorEquilibriumWitness B C) := by
    rw [isInteriorEquilibriumPlane_iff]; simp [interiorEquilibriumWitness_def]
  exact ⟨hstoch, hplane, (adaptiveDynamicsField_eq_zero_iff_plane hC hCB hstoch).mpr hplane⟩

/-- Non-vacuity witness for Theorem 2.13 (`paperThm213_lastCoord_pos_time_not_trajectory`): for any
`B : ℝ` and `C ≠ 0`, the strictly stochastic strategy `p = (1/2, 1/2, 1/2, 1/2)` has nonzero
coordinate-`0` adaptive dynamics drift (`adaptiveDynamicsField 1 (bcPayoffVector B C) p 0 ≠ 0`). -/
theorem exists_strictlyStochastic_adaptiveDynamicsField_zero_ne_zero (B : ℝ) {C : ℝ} (hC : C ≠ 0) :
    ∃ p : Fin 4 → ℝ, IsStrictlyStochastic 1 p ∧
      adaptiveDynamicsField 1 (bcPayoffVector B C) p 0 ≠ 0 := by
  let p : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  have hstoch : IsStrictlyStochastic 1 p := by
    rw [isStrictlyStochastic_iff]
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> (dsimp [p]; norm_num)
  refine ⟨p, hstoch, ?_⟩
  rw [adaptiveDynamicsField_one_bcPayoffVector_of_strictlyStochastic B C hstoch,
    memoryOneExplicitField_def, memoryOneNumerators_def, memoryOneBracket13_def,
    memoryOneDenom_def, memoryOneDenomFactor1_def, memoryOneDenomFactor2_def]
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine div_ne_zero ?_ (by norm_num)
  intro h0; exact hC (by linarith)

end Papers.arxiv_2601_18671
