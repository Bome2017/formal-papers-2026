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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.PiLex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Setup for Alternating Prisoner's Dilemma with Memory N

Formalization of the repeated alternating Prisoner's Dilemma with finite memory `N` and its
adaptive dynamics under standard Lean axioms, following Sections 2.1–2.3 of Balabanova, Duong,
and Hilbe (`arXiv:2601.18671v1`).

## Main declarations

* `Papers.arxiv_2601_18671.Action`, `historyEquiv`, `historyOrderIso`: Binary actions, bit
  encoding, complement `swap`, and lexicographic `2N`-history indexing on `Fin (2 ^ (2 * N))`.
* `Papers.arxiv_2601_18671.DonationPayoffs`, `IsPrisonersDilemma`, `leaderHistoryPayoff`,
  `followerHistoryPayoff`, `tildePayoffVector`, `stagePayoffVector`: Donation-game payoffs,
  `R + P = S + T`, equality of leader/follower history payoffs, and recursive `\mathbf{f}_N`.
* `Papers.arxiv_2601_18671.IsValidStrategy`, `IsStrictlyStochastic`, `shiftAppendOne`,
  `shiftAppendTwo`, `transitionMatrix`: Transition matrix `\mathbf{M}_N`, `N = 1` formula, `16 × 4`
  block recursion, strict positivity of `\mathbf{M}_N^N`, and pure constant-column products.
* `Papers.arxiv_2601_18671.payoffDetNum`, `payoffDetDen`, `stationaryDist`, `expectedPayoff`,
  `adaptiveDynamicsField`, `IsAdaptiveTrajectory`, `IsAdaptiveTrajectoryOn`: Stationary
  distribution, determinant payoff formula, smoothness, and adaptive dynamics ODEs.

## Source correspondence

* Section 2.1 (`main.tex`, lines 117–147, Eq. (2.1)):
  `adaptiveDynamicsField`, `IsAdaptiveTrajectory`, `IsAdaptiveTrajectoryOn`.
* Section 2.2 (`main.tex`, lines 148–300): `DonationPayoffs`, Example 2.1, Lemma 2.3
  (`followerHistoryPayoff_eq_leaderHistoryPayoff`), Lemma 2.4
  (`dotProduct_eq_det_div_of_stationary`, `dotProduct_eq_det_div_of_strictlyStochastic`).
* Section 2.3 (`main.tex`, lines 302–444): Eq. (2.5) (`transitionMatrix_one`), Lemma 2.5
  (`transitionMatrix_succ_block`), Lemma 2.7 (`tildePayoffVector_succ`,
  `stagePayoffVector_eq_leaderHistoryPayoff`).

## Formalization Notes

* Section 2.2 (`main.tex`, line 176): `R + T = S + P` is printed for `R + P = S + T`
  (`DonationPayoffs.reward_add_punishment_eq_sucker_add_temptation`, `R + T ≠ S + P` under Eq. 2.2).
* Section 2.2 (`main.tex`, line 185): `\mathbb{R}^{2N}` is printed for `\mathbb{R}^{2^{2N}}`.
* Section 2.3 (`main.tex`, lines 312, 325): row 4 col 2 of `\mathbf{M}_1` prints `p_{DC}(1-q_{DC})`
  for `p_{DD}(1-q_{DC})` (matching `p_4(1-q_3)` in Eq. (3.1)).
-/

public section

namespace Papers.arxiv_2601_18671

open scoped Matrix

/-! ### Actions and binary encoding -/

/-- Binary choice of a player in one move of the donation game: cooperate (`C`) or defect (`D`). -/
inductive Action : Type | C | D deriving DecidableEq, Repr

namespace Action
instance : Fintype Action where
  elems := {.C, .D}
  complete := by rintro (_ | _) <;> simp
@[simp, grind =] theorem card : Fintype.card Action = 2 := by rfl
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : Action → M) :
    (∑ a : Action, f a) = f .C + f .D := by
  change (({.C, .D} : Finset Action).sum f) = f .C + f .D; simp
/-- Binary digit of an action (`C ↦ 0`, `D ↦ 1`). -/
def toBit : Action → ℕ | .C => 0 | .D => 1
/-- Action decoded from parity (`even ↦ C`, `odd ↦ D`). -/
def ofBit (b : ℕ) : Action := if b % 2 = 0 then .C else .D
/-- Complementary action exchanging cooperation and defection (`C ↔ D`). -/
def swap : Action → Action | .C => .D | .D => .C
/-- Probability of playing action `a` when cooperating with probability `x`. -/
def probFactor (x : ℝ) : Action → ℝ | .C => x | .D => 1 - x
instance : LinearOrder Action :=
  LinearOrder.lift' toBit (by rintro (_ | _) (_ | _) <;> simp [toBit])
@[simp, grind =] theorem toBit_C : Action.C.toBit = 0 := by rfl
@[simp, grind =] theorem toBit_D : Action.D.toBit = 1 := by rfl
theorem toBit_lt_two (a : Action) : a.toBit < 2 := by cases a <;> decide
theorem toBit_le_one (a : Action) : a.toBit ≤ 1 := by cases a <;> decide
@[simp] theorem toBit_mod_two (a : Action) : a.toBit % 2 = a.toBit := by cases a <;> rfl
theorem toBit_injective : Function.Injective toBit := by rintro (_ | _) (_ | _) <;> simp [toBit]
@[simp, grind =] theorem ofBit_zero : ofBit 0 = .C := by rfl
@[simp, grind =] theorem ofBit_one : ofBit 1 = .D := by rfl
@[simp, grind =] theorem ofBit_toBit (a : Action) : ofBit a.toBit = a := by cases a <;> rfl
@[simp, grind =] theorem toBit_ofBit (b : ℕ) : (ofBit b).toBit = b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [ofBit, h, toBit]
@[simp] theorem ofBit_two_mul_add (q r : ℕ) : ofBit (2 * q + r) = ofBit r := by simp [ofBit]
@[simp] theorem ofBit_add_two_mul (r q : ℕ) : ofBit (r + 2 * q) = ofBit r := by
  rw [add_comm, ofBit_two_mul_add]
@[simp, grind =] theorem swap_C : Action.C.swap = .D := by rfl
@[simp, grind =] theorem swap_D : Action.D.swap = .C := by rfl
@[simp, grind =] theorem swap_swap (a : Action) : a.swap.swap = a := by cases a <;> rfl
theorem swap_involutive : Function.Involutive swap := swap_swap
theorem swap_bijective : Function.Bijective swap := swap_involutive.bijective
@[simp] theorem toBit_swap (a : Action) : a.swap.toBit = 1 - a.toBit := by cases a <;> rfl
@[simp] theorem C_lt_D : Action.C < Action.D := by decide
@[simp] theorem C_le (a : Action) : Action.C ≤ a := by cases a <;> decide
@[simp] theorem le_D (a : Action) : a ≤ Action.D := by cases a <;> decide
theorem lt_iff_toBit_lt {a b : Action} : a < b ↔ a.toBit < b.toBit := by rfl
@[simp, grind =] theorem probFactor_C (x : ℝ) : probFactor x .C = x := by rfl
@[simp, grind =] theorem probFactor_D (x : ℝ) : probFactor x .D = 1 - x := by rfl
@[simp] theorem sum_probFactor (x : ℝ) : (∑ a : Action, probFactor x a) = 1 := by
  rw [sum_univ]; simp [probFactor]
@[simp] theorem probFactor_one_sub (x : ℝ) (a : Action) :
    probFactor (1 - x) a = probFactor x a.swap := by cases a <;> simp [probFactor]
theorem probFactor_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (a : Action) :
    0 ≤ probFactor x a := by rcases hx with ⟨_, _⟩; cases a <;> simp [probFactor] <;> linarith
theorem probFactor_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (a : Action) :
    probFactor x a ≤ 1 := by rcases hx with ⟨_, _⟩; cases a <;> simp [probFactor] <;> linarith
theorem probFactor_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (a : Action) :
    0 < probFactor x a := by rcases hx with ⟨_, _⟩; cases a <;> simp [probFactor] <;> linarith

end Action

/-! ### Big-endian binary encoding of `2N`-histories -/
private lemma pow_two_mul_succ (M : ℕ) : 2 ^ (2 * (M + 1)) = 4 * 2 ^ (2 * M) := by
  change 2 ^ (2 * M + 2) = 4 * 2 ^ (2 * M); rw [pow_add]; ring
private lemma block4_lt {P : ℕ} (b : Fin 4) (j : Fin P) : b.1 * P + j.1 < 4 * P := by
  have := Nat.mul_le_mul_right P (show b.1 ≤ 3 by omega); have := j.2; omega
private lemma pow_split_fin {m : ℕ} (j : Fin m) : 2 ^ m = 2 * 2 ^ j.1 * 2 ^ (m - 1 - j.1) := by
  calc 2 ^ m = 2 ^ (1 + j.1 + (m - 1 - j.1)) := congrArg (2 ^ ·) (by omega)
    _ = 2 * 2 ^ j.1 * 2 ^ (m - 1 - j.1) := by rw [pow_add, pow_add, pow_one]
private def actionTupleVal {m : ℕ} (h : Fin m → Action) : ℕ :=
  ∑ k : Fin m, (h k).toBit * 2 ^ (m - 1 - k.1)
private def actionTupleDecode (m : ℕ) (n : ℕ) (k : Fin m) : Action :=
  Action.ofBit (n / 2 ^ (m - 1 - k.1))
private lemma actionTupleVal_cons {m : ℕ} (a : Action) (h : Fin m → Action) :
    actionTupleVal (Fin.cons a h) = a.toBit * 2 ^ m + actionTupleVal h := by
  simp only [actionTupleVal, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero,
    Nat.add_sub_cancel, Nat.sub_zero, Fin.cons_succ, Fin.val_succ]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [show m - (k.1 + 1) = m - 1 - k.1 by omega]
private lemma actionTupleVal_succ {m : ℕ} (h : Fin (m + 1) → Action) :
    actionTupleVal h = (h 0).toBit * 2 ^ m + actionTupleVal (Fin.tail h) := by
  conv_lhs => rw [← Fin.cons_self_tail h]
  exact actionTupleVal_cons (h 0) (Fin.tail h)
private lemma actionTupleVal_snoc {m : ℕ} (h : Fin m → Action) (a : Action) :
    actionTupleVal (Fin.snoc h a) = 2 * actionTupleVal h + a.toBit := by
  simp only [actionTupleVal, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show m - k.1 = (m - 1 - k.1) + 1 by omega, pow_succ]; ring
private lemma actionTupleVal_lt : ∀ {m : ℕ} (h : Fin m → Action), actionTupleVal h < 2 ^ m
  | 0, _ => by simp [actionTupleVal]
  | m + 1, h => by
    rw [actionTupleVal_succ, pow_succ']
    have := Nat.mul_le_mul_right (2 ^ m) (h 0).toBit_le_one
    have := actionTupleVal_lt (Fin.tail h); omega
private lemma actionTupleDecode_val :
    ∀ {m : ℕ} (h : Fin m → Action), actionTupleDecode m (actionTupleVal h) = h
  | 0, _ => funext fun k ↦ k.elim0
  | m + 1, h => funext fun k ↦ Fin.cases (by
      simp only [actionTupleDecode, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
        actionTupleVal_succ]
      rw [add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (actionTupleVal_lt _), zero_add, Action.ofBit_toBit])
    (fun j ↦ by
      simp only [actionTupleDecode, Fin.val_succ, actionTupleVal_succ,
        show m + 1 - 1 - (j.1 + 1) = m - 1 - j.1 by omega]
      rw [show ((h 0).toBit * 2 ^ m + actionTupleVal (Fin.tail h)) / 2 ^ (m - 1 - j.1) =
          2 * ((h 0).toBit * 2 ^ j.1) + actionTupleVal (Fin.tail h) / 2 ^ (m - 1 - j.1) by
        rw [pow_split_fin j, ← mul_assoc, add_comm,
          Nat.add_mul_div_right _ _ (by positivity), add_comm]; ring, Action.ofBit_two_mul_add]
      exact congr_fun (actionTupleDecode_val (Fin.tail h)) j) k
private lemma actionTupleVal_decode :
    ∀ {m n : ℕ}, n < 2 ^ m → actionTupleVal (actionTupleDecode m n) = n
  | 0, n, hn => by simp only [pow_zero, Nat.lt_one_iff] at hn; subst hn; simp [actionTupleVal]
  | m + 1, n, hn => by
    rw [actionTupleVal_succ]
    have hpos : 0 < 2 ^ m := by positivity
    have hq : n / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hn; linarith)
    have h0 : (actionTupleDecode (m + 1) n 0).toBit = n / 2 ^ m := by
      simp only [actionTupleDecode, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
        Action.toBit_ofBit]; exact Nat.mod_eq_of_lt hq
    have htail : Fin.tail (actionTupleDecode (m + 1) n) = actionTupleDecode m (n % 2 ^ m) := by
      funext j; simp only [Fin.tail, actionTupleDecode, Fin.val_succ,
        show m + 1 - 1 - (j.1 + 1) = m - 1 - j.1 by omega]
      conv_lhs => rw [show n = n % 2 ^ m + 2 * (n / 2 ^ m * 2 ^ j.1) * 2 ^ (m - 1 - j.1) by
        calc n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := (Nat.div_add_mod n (2 ^ m)).symm
          _ = _ := by rw [pow_split_fin j]; ring]
      rw [Nat.add_mul_div_right _ _ (by positivity), Action.ofBit_add_two_mul]
    rw [h0, htail, actionTupleVal_decode (Nat.mod_lt n hpos)]; linarith [Nat.div_add_mod n (2 ^ m)]
private lemma actionTupleVal_strictMono : ∀ {m : ℕ} {h₁ h₂ : Fin m → Action},
    Pi.Lex (· < ·) (· < ·) h₁ h₂ → actionTupleVal h₁ < actionTupleVal h₂
  | 0, _, _, ⟨k, _, _⟩ => k.elim0
  | m + 1, h₁, h₂, ⟨k, heq, hlt⟩ => by
    rw [actionTupleVal_succ h₁, actionTupleVal_succ h₂]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · have hb : (h₁ 0).toBit = 0 ∧ (h₂ 0).toBit = 1 := by
        rcases h1 : h₁ 0 <;> rcases h2 : h₂ 0 <;> simp_all [Action.lt_iff_toBit_lt, Action.toBit]
      have := actionTupleVal_lt (Fin.tail h₁); rw [hb.1, hb.2]; omega
    · have hih := @actionTupleVal_strictMono m (Fin.tail h₁) (Fin.tail h₂)
        ⟨j, fun i hi ↦ heq i.succ (Fin.succ_lt_succ_iff.mpr hi), hlt⟩
      rw [heq 0 (Fin.succ_pos j)]; omega
private lemma actionTupleVal_swap : ∀ {m : ℕ} (h : Fin m → Action),
    actionTupleVal (Action.swap ∘ h) = 2 ^ m - 1 - actionTupleVal h
  | 0, _ => by simp [actionTupleVal]
  | m + 1, h => by
    have htail : Fin.tail (Action.swap ∘ h) = Action.swap ∘ Fin.tail h := rfl
    rw [actionTupleVal_succ (Action.swap ∘ h), htail, actionTupleVal_swap (Fin.tail h),
      actionTupleVal_succ h, Function.comp_apply, Action.toBit_swap, pow_succ']
    have := actionTupleVal_lt (Fin.tail h)
    have := Nat.mul_le_mul_right (2 ^ m) (h 0).toBit_le_one
    have : (1 - (h 0).toBit) * 2 ^ m = 2 ^ m - (h 0).toBit * 2 ^ m := by
      rcases h 0 with _ | _ <;> simp [Action.toBit]
    omega
/-- Big-endian binary bijection between `2N`-action histories and `Fin (2 ^ (2 * N))`. -/
def historyEquiv (N : ℕ) : (Fin (2 * N) → Action) ≃ Fin (2 ^ (2 * N)) :=
  ⟨fun h ↦ ⟨actionTupleVal h, actionTupleVal_lt h⟩, fun i ↦ actionTupleDecode (2 * N) i.1,
   fun h ↦ actionTupleDecode_val h, fun i ↦ Fin.ext (actionTupleVal_decode i.2)⟩
/-- Lexicographic order isomorphism (`C < D`, most significant index `0`) between `2N`-action
histories and `Fin (2 ^ (2 * N))`. -/
def historyOrderIso (N : ℕ) : Lex (Fin (2 * N) → Action) ≃o Fin (2 ^ (2 * N)) :=
  ⟨ofLex.trans (historyEquiv N), StrictMono.le_iff_le fun _ _ hxy ↦ actionTupleVal_strictMono hxy⟩
@[simp, grind =] theorem val_historyEquiv (N : ℕ) (h : Fin (2 * N) → Action) :
    (historyEquiv N h).1 = ∑ k : Fin (2 * N), (h k).toBit * 2 ^ (2 * N - 1 - k.1) := by rfl
@[simp, grind =] theorem historyEquiv_symm_apply (N : ℕ) (i : Fin (2 ^ (2 * N)))
    (k : Fin (2 * N)) :
    (historyEquiv N).symm i k = Action.ofBit (i.1 / 2 ^ (2 * N - 1 - k.1)) := by rfl
@[simp] theorem historyOrderIso_toLex (N : ℕ) (h : Fin (2 * N) → Action) :
    historyOrderIso N (toLex h) = historyEquiv N h := by rfl
@[simp] theorem ofLex_historyOrderIso_symm (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    ofLex ((historyOrderIso N).symm i) = (historyEquiv N).symm i := by rfl
theorem historyEquiv_lt_iff_lex {N : ℕ} {h₁ h₂ : Fin (2 * N) → Action} :
    historyEquiv N h₁ < historyEquiv N h₂ ↔ Pi.Lex (· < ·) (· < ·) h₁ h₂ :=
  (historyOrderIso N).lt_iff_lt (x := toLex h₁) (y := toLex h₂)
/-- The last state index `2^(2N) - 1` (corresponding to constant defection `DD...D`). -/
def lastState (N : ℕ) : Fin (2 ^ (2 * N)) := ⟨2 ^ (2 * N) - 1, Nat.sub_one_lt (by positivity)⟩
@[simp, grind =] theorem val_lastState (N : ℕ) : (lastState N).1 = 2 ^ (2 * N) - 1 := by rfl
@[simp] theorem rev_zero_eq_lastState (N : ℕ) : (0 : Fin (2 ^ (2 * N))).rev = lastState N := by
  ext; simp [Fin.rev]
@[simp] theorem rev_lastState (N : ℕ) : (lastState N).rev = 0 := by
  rw [← rev_zero_eq_lastState, Fin.rev_rev]
@[simp] theorem historyEquiv_const_C (N : ℕ) : historyEquiv N (fun _ ↦ Action.C) = 0 := by
  ext; simp
@[simp] theorem historyEquiv_symm_zero (N : ℕ) :
    (historyEquiv N).symm 0 = fun _ ↦ Action.C := by rw [Equiv.symm_apply_eq, historyEquiv_const_C]
@[simp] theorem historyEquiv_swap_comp (N : ℕ) (h : Fin (2 * N) → Action) :
    historyEquiv N (Action.swap ∘ h) = (historyEquiv N h).rev := by
  ext; change actionTupleVal (Action.swap ∘ h) = 2 ^ (2 * N) - (actionTupleVal h + 1)
  have := actionTupleVal_lt h; rw [actionTupleVal_swap]; omega
@[simp] theorem historyEquiv_const_D (N : ℕ) :
    historyEquiv N (fun _ ↦ Action.D) = lastState N := by
  rw [show (fun _ : Fin (2 * N) ↦ Action.D) = Action.swap ∘ fun _ ↦ Action.C from rfl,
    historyEquiv_swap_comp, historyEquiv_const_C, rev_zero_eq_lastState]
@[simp] theorem historyEquiv_symm_lastState (N : ℕ) :
    (historyEquiv N).symm (lastState N) = fun _ ↦ Action.D := by
  rw [Equiv.symm_apply_eq, historyEquiv_const_D]
/-- Reversing a state index swaps every action in the corresponding `2N`-history. -/
theorem historyEquiv_symm_rev (N : ℕ) (i : Fin (2 ^ (2 * N))) (k : Fin (2 * N)) :
    (historyEquiv N).symm i.rev k = ((historyEquiv N).symm i k).swap := by
  rw [show i.rev = historyEquiv N (Action.swap ∘ (historyEquiv N).symm i) by
    rw [historyEquiv_swap_comp, Equiv.apply_symm_apply], Equiv.symm_apply_apply]; rfl
@[simp] theorem historyEquiv_one_CC : historyEquiv 1 ![.C, .C] = 0 := by decide
@[simp] theorem historyEquiv_one_CD : historyEquiv 1 ![.C, .D] = 1 := by decide
@[simp] theorem historyEquiv_one_DC : historyEquiv 1 ![.D, .C] = 2 := by decide
@[simp] theorem historyEquiv_one_DD : historyEquiv 1 ![.D, .D] = 3 := by decide
/-- State index `0` in memory `1` decodes to `![Action.C, Action.C]`. -/
theorem historyEquiv_one_symm_zero : (historyEquiv 1).symm 0 = ![.C, .C] := by decide
@[simp] theorem historyEquiv_one_symm_one : (historyEquiv 1).symm 1 = ![.C, .D] := by decide
@[simp] theorem historyEquiv_one_symm_two : (historyEquiv 1).symm 2 = ![.D, .C] := by decide
@[simp] theorem historyEquiv_one_symm_three : (historyEquiv 1).symm 3 = ![.D, .D] := by decide
/-- Pair of actions `(p_choice, q_choice)` in round `k` of a leader's `2N`-history. -/
def leaderRoundPair (N : ℕ) (h : Fin (2 * N) → Action) (k : Fin N) : Action × Action :=
  (h ⟨2 * k.1, by omega⟩, h ⟨2 * k.1 + 1, by omega⟩)
/-- Pair of actions `(p_choice, q_choice)` in complete past round `k` of a follower's history. -/
def followerPastRoundPair (N : ℕ) (h : Fin (2 * N) → Action) (k : Fin (N - 1)) : Action × Action :=
  (h ⟨2 * k.1 + 1, by omega⟩, h ⟨2 * k.1 + 2, by omega⟩)
/-- Definitional unfolding of `leaderRoundPair`. -/
theorem leaderRoundPair_def (N : ℕ) (h : Fin (2 * N) → Action) (k : Fin N) :
    leaderRoundPair N h k = (h ⟨2 * k.1, by omega⟩, h ⟨2 * k.1 + 1, by omega⟩) := by rfl
/-- Definitional unfolding of `followerPastRoundPair`. -/
theorem followerPastRoundPair_def (N : ℕ) (h : Fin (2 * N) → Action) (k : Fin (N - 1)) :
    followerPastRoundPair N h k = (h ⟨2 * k.1 + 1, by omega⟩, h ⟨2 * k.1 + 2, by omega⟩) := by rfl
/-- Concrete memory-`3` leader history `CDDCDD` (`N = 3`). -/
def exampleLeaderHistory : Fin (2 * 3) → Action := ![.C, .D, .D, .C, .D, .D]
/-- Concrete memory-`3` follower history `CDCCDC` (`N = 3`). -/
def exampleFollowerHistory : Fin (2 * 3) → Action := ![.C, .D, .C, .C, .D, .C]
theorem exampleLeaderHistory_index_and_rounds :
    historyEquiv 3 exampleLeaderHistory = 27 ∧
      leaderRoundPair 3 exampleLeaderHistory 0 = (.C, .D) ∧
      leaderRoundPair 3 exampleLeaderHistory 1 = (.D, .C) ∧
      leaderRoundPair 3 exampleLeaderHistory 2 = (.D, .D) := by decide
theorem exampleFollowerHistory_index_and_rounds :
    historyEquiv 3 exampleFollowerHistory = 18 ∧ exampleFollowerHistory 0 = .C ∧
      followerPastRoundPair 3 exampleFollowerHistory 0 = (.D, .C) ∧
      followerPastRoundPair 3 exampleFollowerHistory 1 = (.C, .D) ∧
      exampleFollowerHistory 5 = .C := by decide

/-! ### Donation game payoffs and history payoff vectors -/
/-- Payoff parameters `(a, b, c, d)` of a single choice in the alternating donation game. -/
@[ext] structure DonationPayoffs where
  /-- Actor's immediate payoff from cooperating (`C`). -/ a : ℝ
  /-- Co-player's immediate payoff when the actor cooperates (`C`). -/ b : ℝ
  /-- Actor's immediate payoff from defecting (`D`). -/ c : ℝ
  /-- Co-player's immediate payoff when the actor defects (`D`). -/ d : ℝ

namespace DonationPayoffs
/-- Donation-game Prisoner's Dilemma inequalities `a < c` and `c - a < b - d`. -/
def IsPrisonersDilemma (g : DonationPayoffs) : Prop := g.a < g.c ∧ g.c - g.a < g.b - g.d
theorem isPrisonersDilemma_def (g : DonationPayoffs) :
    g.IsPrisonersDilemma = (g.a < g.c ∧ g.c - g.a < g.b - g.d) := by rfl
@[simp, grind =] theorem isPrisonersDilemma_iff (g : DonationPayoffs) :
    g.IsPrisonersDilemma ↔ g.a < g.c ∧ g.c - g.a < g.b - g.d := by rfl
/-- Mutual cooperation stage payoff `R = b + a`. -/
def reward (g : DonationPayoffs) : ℝ := g.b + g.a
/-- Sucker's stage payoff `S = a + d`. -/
def sucker (g : DonationPayoffs) : ℝ := g.a + g.d
/-- Temptation stage payoff `T = c + b`. -/
def temptation (g : DonationPayoffs) : ℝ := g.c + g.b
/-- Mutual defection stage payoff `P = c + d`. -/
def punishment (g : DonationPayoffs) : ℝ := g.c + g.d
/-- Definitional unfolding of `DonationPayoffs.reward`. -/
theorem reward_def (g : DonationPayoffs) : g.reward = g.b + g.a := by rfl
/-- Definitional unfolding of `DonationPayoffs.sucker`. -/
theorem sucker_def (g : DonationPayoffs) : g.sucker = g.a + g.d := by rfl
/-- Definitional unfolding of `DonationPayoffs.temptation`. -/
theorem temptation_def (g : DonationPayoffs) : g.temptation = g.c + g.b := by rfl
/-- Definitional unfolding of `DonationPayoffs.punishment`. -/
theorem punishment_def (g : DonationPayoffs) : g.punishment = g.c + g.d := by rfl
/-- Payoff received by a player from their own choice (`C ↦ a`, `D ↦ c`). -/
def ownPayoff (g : DonationPayoffs) : Action → ℝ | .C => g.a | .D => g.c
/-- Payoff received by a player from the opponent's choice (`C ↦ b`, `D ↦ d`). -/
def oppPayoff (g : DonationPayoffs) : Action → ℝ | .C => g.b | .D => g.d
/-- One-round payoff `(own_action, opp_action) ↦ {R, S, T, P}`. -/
def roundPayoff (g : DonationPayoffs) : Action → Action → ℝ
  | .C, .C => g.reward | .C, .D => g.sucker | .D, .C => g.temptation | .D, .D => g.punishment
@[simp, grind =] theorem ownPayoff_C (g : DonationPayoffs) : g.ownPayoff .C = g.a := by rfl
@[simp, grind =] theorem ownPayoff_D (g : DonationPayoffs) : g.ownPayoff .D = g.c := by rfl
@[simp, grind =] theorem oppPayoff_C (g : DonationPayoffs) : g.oppPayoff .C = g.b := by rfl
@[simp, grind =] theorem oppPayoff_D (g : DonationPayoffs) : g.oppPayoff .D = g.d := by rfl
@[simp, grind =] theorem roundPayoff_CC (g : DonationPayoffs) :
    g.roundPayoff .C .C = g.reward := by rfl
@[simp, grind =] theorem roundPayoff_CD (g : DonationPayoffs) :
    g.roundPayoff .C .D = g.sucker := by rfl
@[simp, grind =] theorem roundPayoff_DC (g : DonationPayoffs) :
    g.roundPayoff .D .C = g.temptation := by rfl
@[simp, grind =] theorem roundPayoff_DD (g : DonationPayoffs) :
    g.roundPayoff .D .D = g.punishment := by rfl
theorem roundPayoff_eq_own_add_opp (g : DonationPayoffs) (x y : Action) :
    g.roundPayoff x y = g.ownPayoff x + g.oppPayoff y := by
  cases x <;> cases y <;> simp [roundPayoff, reward, sucker, temptation, punishment, add_comm]
/-- Equal-gains-from-switching identity `R + P = S + T` for donation-game payoffs. -/
theorem reward_add_punishment_eq_sucker_add_temptation (g : DonationPayoffs) :
    g.reward + g.punishment = g.sucker + g.temptation := by
  simp only [reward, punishment, sucker, temptation]; ring
theorem sucker_lt_punishment {g : DonationPayoffs} (hg : g.IsPrisonersDilemma) :
    g.sucker < g.punishment := by rcases hg with ⟨_, _⟩; simp only [sucker, punishment]; linarith
theorem punishment_lt_reward {g : DonationPayoffs} (hg : g.IsPrisonersDilemma) :
    g.punishment < g.reward := by rcases hg with ⟨_, _⟩; simp only [punishment, reward]; linarith
theorem reward_lt_temptation {g : DonationPayoffs} (hg : g.IsPrisonersDilemma) :
    g.reward < g.temptation := by rcases hg with ⟨_, _⟩; simp only [reward, temptation]; linarith
/-- Under the Prisoner's Dilemma conditions, `R + T ≠ S + P` (in fact `S + P < R + T`). -/
theorem reward_add_temptation_ne_sucker_add_punishment {g : DonationPayoffs}
    (hg : g.IsPrisonersDilemma) : g.reward + g.temptation ≠ g.sucker + g.punishment := by
  rcases hg with ⟨_, _⟩; simp only [reward, temptation, sucker, punishment]; linarith

end DonationPayoffs
/-- Average payoff of the leading player `p` over `N` complete rounds `(h (2k), h (2k + 1))`. -/
noncomputable def leaderHistoryPayoff (g : DonationPayoffs) (N : ℕ) (h : Fin (2 * N) → Action) :
    ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, g.roundPayoff (h ⟨2 * k.1, by omega⟩) (h ⟨2 * k.1 + 1, by omega⟩)
/-- Average payoff of the following player `q` over `2N` staggered choices. -/
noncomputable def followerHistoryPayoff (g : DonationPayoffs) (N : ℕ) (h : Fin (2 * N) → Action) :
    ℝ := (N : ℝ)⁻¹ * ∑ m : Fin (2 * N), if m.1 % 2 = 0 then g.ownPayoff (h m) else g.oppPayoff (h m)
theorem leaderHistoryPayoff_def (g : DonationPayoffs) (N : ℕ) (h : Fin (2 * N) → Action) :
    leaderHistoryPayoff g N h = (N : ℝ)⁻¹ *
      ∑ k : Fin N, g.roundPayoff (h ⟨2 * k.1, by omega⟩) (h ⟨2 * k.1 + 1, by omega⟩) := by rfl
theorem followerHistoryPayoff_def (g : DonationPayoffs) (N : ℕ) (h : Fin (2 * N) → Action) :
    followerHistoryPayoff g N h = (N : ℝ)⁻¹ * ∑ m : Fin (2 * N),
      if m.1 % 2 = 0 then g.ownPayoff (h m) else g.oppPayoff (h m) := by rfl
private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (N : ℕ) (φ : Fin (2 * N) → M) :
    (∑ m : Fin (2 * N), φ m) =
      ∑ k : Fin N, (φ ⟨2 * k.1, by omega⟩ + φ ⟨2 * k.1 + 1, by omega⟩) := by
  induction N with | zero => simp | succ n ih =>
    change (∑ m : Fin ((2 * n + 1) + 1), φ m) = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := n)]
    rw [show (∑ i : Fin (2 * n), φ i.castSucc.castSucc) = ∑ m : Fin (2 * n), φ ⟨m.1, by omega⟩
      from rfl, ih (fun m ↦ φ ⟨m.1, by omega⟩), add_assoc]; rfl
/-- Well-definedness of the stage payoff vector: for every memory length `N` and identical game
history `h`, the follower's staggered average payoff equals the leader's average payoff. -/
@[simp] theorem followerHistoryPayoff_eq_leaderHistoryPayoff (g : DonationPayoffs) (N : ℕ)
    (h : Fin (2 * N) → Action) : followerHistoryPayoff g N h = leaderHistoryPayoff g N h := by
  simp only [followerHistoryPayoff, leaderHistoryPayoff, sum_fin_two_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [show (2 * k.1) % 2 = 0 by omega, show ¬ ((2 * k.1 + 1) % 2 = 0) by omega,
    ↓reduceIte, g.roundPayoff_eq_own_add_opp]
/-- Unnormalized cumulative stage payoff vector `\widetilde{\mathbf{f}}_N` constructed recursively
from stage payoffs `(R, S, T, P)`. -/
def tildePayoffVector (R S T P : ℝ) : (N : ℕ) → Fin (2 ^ (2 * N)) → ℝ
  | 0, _ => 0
  | M + 1, i =>
    tildePayoffVector R S T P M ⟨i.1 % 2 ^ (2 * M), Nat.mod_lt _ (by positivity)⟩ +
      ![R, S, T, P] ⟨i.1 / 2 ^ (2 * M),
        Nat.div_lt_of_lt_mul (by linarith [i.2, pow_two_mul_succ M])⟩
/-- Normalized stage payoff vector `\mathbf{f}_N = N⁻¹ • \widetilde{\mathbf{f}}_N`. -/
noncomputable def stagePayoffVector (R S T P : ℝ) (N : ℕ) (i : Fin (2 ^ (2 * N))) : ℝ :=
  (N : ℝ)⁻¹ * tildePayoffVector R S T P N i
theorem stagePayoffVector_def (R S T P : ℝ) (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    stagePayoffVector R S T P N i = (N : ℝ)⁻¹ * tildePayoffVector R S T P N i := by rfl
@[simp] theorem tildePayoffVector_zero (R S T P : ℝ) (i : Fin (2 ^ (2 * 0))) :
    tildePayoffVector R S T P 0 i = 0 := by rfl
/-- Base case `N = 1`: `\widetilde{\mathbf{f}}_1 = (R, S, T, P)`. -/
@[simp] theorem tildePayoffVector_one (R S T P : ℝ) :
    tildePayoffVector R S T P 1 = ![R, S, T, P] := by
  funext i; fin_cases i <;> simp [tildePayoffVector]
/-- Base case `N = 1`: `\mathbf{f}_1 = (R, S, T, P)`. -/
@[simp] theorem stagePayoffVector_one (R S T P : ℝ) :
    stagePayoffVector R S T P 1 = ![R, S, T, P] := by
  funext i; simp [stagePayoffVector, tildePayoffVector_one]
/-- Four-block recursive formula for `\widetilde{\mathbf{f}}_{M+1}`: block `b ∈ {0, 1, 2, 3}`
adds `R`, `S`, `T`, or `P` respectively to `\widetilde{\mathbf{f}}_M`. -/
theorem tildePayoffVector_succ (R S T P : ℝ) (M : ℕ) (b : Fin 4) (j : Fin (2 ^ (2 * M))) :
    tildePayoffVector R S T P (M + 1)
        ⟨b.1 * 2 ^ (2 * M) + j.1, by rw [pow_two_mul_succ]; exact block4_lt b j⟩ =
      tildePayoffVector R S T P M j + ![R, S, T, P] b := by
  simp only [tildePayoffVector]
  have hmod : (b.1 * 2 ^ (2 * M) + j.1) % 2 ^ (2 * M) = j.1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hdiv : (b.1 * 2 ^ (2 * M) + j.1) / 2 ^ (2 * M) = b.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt j.2, zero_add]
  congr 2 <;> ext <;> simp [hmod, hdiv]
private lemma tildePayoffVector_historyEquiv (g : DonationPayoffs) :
    ∀ (N : ℕ) (h : Fin (2 * N) → Action),
      tildePayoffVector g.reward g.sucker g.temptation g.punishment N (historyEquiv N h) =
        ∑ k : Fin N, g.roundPayoff (h ⟨2 * k.1, by omega⟩) (h ⟨2 * k.1 + 1, by omega⟩)
  | 0, _ => by simp
  | M + 1, h => by
    let hTail : Fin (2 * M) → Action := Fin.tail (Fin.tail h)
    let b : Fin 4 := ⟨2 * (h 0).toBit + (h 1).toBit, by
      have := (h 0).toBit_lt_two; have := (h 1).toBit_lt_two; omega⟩
    have hval : (historyEquiv (M + 1) h).1 = b.1 * 2 ^ (2 * M) + (historyEquiv M hTail).1 := by
      change actionTupleVal h = b.1 * 2 ^ (2 * M) + actionTupleVal hTail
      rw [actionTupleVal_succ (m := 2 * M + 1) h,
        actionTupleVal_succ (m := 2 * M) (Fin.tail h), pow_succ']
      rw [show Fin.tail h 0 = h 1 from rfl]
      change (h 0).toBit * (2 * 2 ^ (2 * M)) +
          ((h 1).toBit * 2 ^ (2 * M) + actionTupleVal hTail) =
        (2 * (h 0).toBit + (h 1).toBit) * 2 ^ (2 * M) + actionTupleVal hTail
      ring
    rw [Fin.ext hval (b := ⟨b.1 * 2 ^ (2 * M) + (historyEquiv M hTail).1, by
        rw [pow_two_mul_succ]; exact block4_lt b _⟩), tildePayoffVector_succ,
      tildePayoffVector_historyEquiv g M hTail, Fin.sum_univ_succ, add_comm]
    congr 1; rcases h0 : h 0 <;> rcases h1 : h 1 <;> simp [b, h0, h1]
/-- Equivalence between the recursively defined stage payoff vector `\mathbf{f}_N` and the
leader's average payoff over `N` rounds. -/
theorem stagePayoffVector_eq_leaderHistoryPayoff (g : DonationPayoffs) (N : ℕ)
    (i : Fin (2 ^ (2 * N))) :
    stagePayoffVector g.reward g.sucker g.temptation g.punishment N i =
      leaderHistoryPayoff g N ((historyEquiv N).symm i) := by
  simp only [stagePayoffVector, leaderHistoryPayoff]; congr 1
  simpa using tildePayoffVector_historyEquiv g N ((historyEquiv N).symm i)

/-! ### Strategies and the alternating Markov transition matrix -/
/-- A memory-`N` strategy `p : Fin (2 ^ (2 * N)) → ℝ` is valid if all entries lie in `[0, 1]`. -/
def IsValidStrategy (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) : Prop := ∀ i, p i ∈ Set.Icc (0 : ℝ) 1
/-- A memory-`N` strategy `p` is strictly stochastic if all entries lie in `(0, 1)`. -/
def IsStrictlyStochastic (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) : Prop := ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1
theorem isValidStrategy_def (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) :
    IsValidStrategy N p = ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by rfl
theorem isStrictlyStochastic_def (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) :
    IsStrictlyStochastic N p = ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 := by rfl
@[simp, grind =] theorem isValidStrategy_iff (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) :
    IsValidStrategy N p ↔ ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by rfl
@[simp, grind =] theorem isStrictlyStochastic_iff (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) :
    IsStrictlyStochastic N p ↔ ∀ i, 0 < p i ∧ p i < 1 := by rfl
theorem IsStrictlyStochastic.isValidStrategy {N : ℕ} {p : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) : IsValidStrategy N p := fun i ↦ Set.Ioo_subset_Icc_self (hp i)
/-- Tuple-level left shift by one move, forgetting `h 0` and appending `a_p` at the end. -/
def shiftHistoryOne (N : ℕ) (h : Fin (2 * N) → Action) (a_p : Action) : Fin (2 * N) → Action :=
  fun k ↦ if hk : k.1 + 1 < 2 * N then h ⟨k.1 + 1, hk⟩ else a_p
/-- Tuple-level left shift by two moves, forgetting `h 0, h 1` and appending `a_p, a_q`. -/
def shiftHistoryTwo (N : ℕ) (h : Fin (2 * N) → Action) (a_p a_q : Action) : Fin (2 * N) → Action :=
  fun k ↦ if hk2 : k.1 + 2 < 2 * N then h ⟨k.1 + 2, hk2⟩ else if k.1 + 1 < 2 * N then a_p else a_q
/-- Coordinatewise evaluation of `shiftHistoryOne`. -/
theorem shiftHistoryOne_apply (N : ℕ) (h : Fin (2 * N) → Action) (a_p : Action) (k : Fin (2 * N)) :
    shiftHistoryOne N h a_p k = if hk : k.1 + 1 < 2 * N then h ⟨k.1 + 1, hk⟩ else a_p := by rfl
/-- Coordinatewise evaluation of `shiftHistoryTwo`. -/
theorem shiftHistoryTwo_apply (N : ℕ) (h : Fin (2 * N) → Action) (a_p a_q : Action)
    (k : Fin (2 * N)) :
    shiftHistoryTwo N h a_p a_q k =
      if hk2 : k.1 + 2 < 2 * N then h ⟨k.1 + 2, hk2⟩
      else if k.1 + 1 < 2 * N then a_p else a_q := by rfl
@[simp] theorem shiftHistoryOne_shiftHistoryOne (N : ℕ) (h : Fin (2 * N) → Action)
    (a_p a_q : Action) :
    shiftHistoryOne N (shiftHistoryOne N h a_p) a_q = shiftHistoryTwo N h a_p a_q := by
  funext k; simp only [shiftHistoryOne, shiftHistoryTwo]
  by_cases h1 : k.1 + 1 < 2 * N
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
  · simp [h1, show ¬ (k.1 + 2 < 2 * N) by omega]
/-- Index-level single-move shift `(h_1, h_2, ..., h_{2N}) ↦ (h_2, ..., h_{2N}, a_p)`. -/
def shiftAppendOne (N : ℕ) (r : Fin (2 ^ (2 * N))) (a_p : Action) : Fin (2 ^ (2 * N)) :=
  ⟨(2 * (r.1 % 2 ^ (2 * N - 1)) + a_p.toBit) % 2 ^ (2 * N), Nat.mod_lt _ (by positivity)⟩
/-- Index-level full-round shift `(h_1, h_2, ..., h_{2N}) ↦ (h_3, ..., h_{2N}, a_p, a_q)`. -/
def shiftAppendTwo (N : ℕ) (r : Fin (2 ^ (2 * N))) (a_p a_q : Action) : Fin (2 ^ (2 * N)) :=
  ⟨(4 * (r.1 % 2 ^ (2 * N - 2)) + 2 * a_p.toBit + a_q.toBit) % 2 ^ (2 * N),
    Nat.mod_lt _ (by positivity)⟩
@[simp, grind =] theorem val_shiftAppendOne {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p : Action) : (shiftAppendOne N r a_p).1 = 2 * (r.1 % 2 ^ (2 * N - 1)) + a_p.toBit := by
  simp only [shiftAppendOne]
  have hpow : 2 ^ (2 * N) = 2 * 2 ^ (2 * N - 1) :=
    (congrArg (2 ^ ·) (by omega : 2 * N = (2 * N - 1) + 1)).trans (pow_succ' _ _)
  have := Nat.mod_lt r.1 (show 0 < 2 ^ (2 * N - 1) by positivity)
  have := a_p.toBit_lt_two; exact Nat.mod_eq_of_lt (by omega)
@[simp, grind =] theorem val_shiftAppendTwo {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p a_q : Action) :
    (shiftAppendTwo N r a_p a_q).1 = 4 * (r.1 % 2 ^ (2 * N - 2)) + 2 * a_p.toBit + a_q.toBit := by
  simp only [shiftAppendTwo]
  have hpow : 2 ^ (2 * N) = 4 * 2 ^ (2 * N - 2) := by
    calc 2 ^ (2 * N) = 2 ^ ((2 * N - 2) + 2) := congrArg (2 ^ ·) (by omega)
      _ = 4 * 2 ^ (2 * N - 2) := by rw [pow_add]; ring
  have := Nat.mod_lt r.1 (show 0 < 2 ^ (2 * N - 2) by positivity)
  have := a_p.toBit_lt_two; have := a_q.toBit_lt_two; exact Nat.mod_eq_of_lt (by omega)
@[simp] theorem shiftAppendOne_shiftAppendOne {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p a_q : Action) :
    shiftAppendOne N (shiftAppendOne N r a_p) a_q = shiftAppendTwo N r a_p a_q := by
  ext; rw [val_shiftAppendOne hN, val_shiftAppendOne hN, val_shiftAppendTwo hN]
  let P := 2 ^ (2 * N - 2); have hPpos : 0 < P := by positivity
  rw [(congrArg (2 ^ ·) (by omega : 2 * N - 1 = (2 * N - 2) + 1)).trans (pow_succ' 2 (2 * N - 2))]
  have hr : r.1 % (2 * P) = (r.1 / P % 2) * P + r.1 % P := by
    have h1 := Nat.mod_mul_right_div_self r.1 P 2; rw [mul_comm P 2] at h1
    have h2 := Nat.div_add_mod (r.1 % (2 * P)) P
    rw [h1, Nat.mod_mod_of_dvd r.1 ⟨2, mul_comm 2 P⟩, mul_comm P _] at h2; exact h2.symm
  have hlt : 2 * (r.1 % P) + a_p.toBit < 2 * P := by
    have := Nat.mod_lt r.1 hPpos; have := a_p.toBit_lt_two; omega
  rw [show 2 * (r.1 % (2 * P)) + a_p.toBit =
      (2 * (r.1 % P) + a_p.toBit) + (r.1 / P % 2) * (2 * P) by rw [hr]; ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; ring
/-- Correspondence between arithmetic `shiftAppendOne` and tuple `shiftHistoryOne`. -/
@[simp] theorem historyEquiv_shiftHistoryOne {N : ℕ} (hN : 0 < N) (h : Fin (2 * N) → Action)
    (a_p : Action) :
    historyEquiv N (shiftHistoryOne N h a_p) = shiftAppendOne N (historyEquiv N h) a_p := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  ext; rw [val_shiftAppendOne hN]
  let hTail : Fin (2 * M + 1) → Action := Fin.tail (n := 2 * M + 1) h
  have hsnoc : shiftHistoryOne (M + 1) h a_p =
      Fin.snoc (n := 2 * M + 1) (α := fun _ ↦ Action) hTail a_p := by
    funext k; simp only [shiftHistoryOne, hTail, Fin.snoc, Fin.tail]
    by_cases hk : k.1 + 1 < 2 * (M + 1)
    · simp [hk, show k.1 < 2 * M + 1 by omega]; rfl
    · simp [hk, show ¬ (k.1 < 2 * M + 1) by omega]
  change actionTupleVal (shiftHistoryOne (M + 1) h a_p) =
    2 * (actionTupleVal h % 2 ^ (2 * M + 1)) + a_p.toBit
  rw [hsnoc, actionTupleVal_snoc, actionTupleVal_succ (m := 2 * M + 1) h,
    add_comm ((h 0).toBit * _), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (actionTupleVal_lt hTail)]
/-- Correspondence between arithmetic `shiftAppendTwo` and tuple `shiftHistoryTwo`. -/
@[simp] theorem historyEquiv_shiftHistoryTwo {N : ℕ} (hN : 0 < N) (h : Fin (2 * N) → Action)
    (a_p a_q : Action) :
    historyEquiv N (shiftHistoryTwo N h a_p a_q) = shiftAppendTwo N (historyEquiv N h) a_p a_q := by
  rw [← shiftHistoryOne_shiftHistoryOne, historyEquiv_shiftHistoryOne hN,
    historyEquiv_shiftHistoryOne hN, shiftAppendOne_shiftAppendOne hN]
/-- Transition matrix `\mathbf{M}_N(\mathbf{p}, \mathbf{q})` of the alternating donation game with
memory `N`. -/
def transitionMatrix (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) :
    Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  Matrix.of fun r c ↦ ∑ a_p : Action, ∑ a_q : Action, if shiftAppendTwo N r a_p a_q = c then
    Action.probFactor (p r) a_p * Action.probFactor (q (shiftAppendOne N r a_p)) a_q else 0
theorem transitionMatrix_apply (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) (r c : Fin (2 ^ (2 * N))) :
    transitionMatrix N p q r c = ∑ a_p : Action, ∑ a_q : Action,
      if shiftAppendTwo N r a_p a_q = c then
        Action.probFactor (p r) a_p * Action.probFactor (q (shiftAppendOne N r a_p)) a_q
      else 0 := by rfl
@[simp] theorem transitionMatrix_zero (p q : Fin (2 ^ (2 * 0)) → ℝ) :
    transitionMatrix 0 p q = 1 := by
  ext r c; fin_cases r; fin_cases c
  have hs : ∀ a_p a_q, shiftAppendTwo 0 0 a_p a_q = 0 := fun _ _ ↦ by ext; simp [shiftAppendTwo]
  have hs1 : ∀ a_p, shiftAppendOne 0 0 a_p = 0 := fun _ ↦ by ext; simp [shiftAppendOne]
  simp [transitionMatrix_apply, hs, hs1, ← Finset.mul_sum]
/-- Closed-form entry formula for `transitionMatrix N p q r c` when `0 < N`. -/
theorem transitionMatrix_apply_of_pos {N : ℕ} (hN : 0 < N) (p q : Fin (2 ^ (2 * N)) → ℝ)
    (r c : Fin (2 ^ (2 * N))) :
    transitionMatrix N p q r c = if c.1 / 4 = r.1 % 2 ^ (2 * N - 2) then
      Action.probFactor (p r) (Action.ofBit (c.1 / 2)) *
        Action.probFactor (q (shiftAppendOne N r (Action.ofBit (c.1 / 2)))) (Action.ofBit c.1)
      else 0 := by
  rw [transitionMatrix_apply]; split_ifs with hdiv
  · have hiff : ∀ a_p a_q : Action, shiftAppendTwo N r a_p a_q = c ↔
        a_p = Action.ofBit (c.1 / 2) ∧ a_q = Action.ofBit c.1 := by
      intro a_p a_q; rw [Fin.ext_iff, val_shiftAppendTwo hN, ← hdiv]
      have := a_p.toBit_lt_two; have := a_q.toBit_lt_two
      refine ⟨fun h ↦ ⟨Action.toBit_injective ((by omega : a_p.toBit = c.1 / 2 % 2).trans
          (Action.toBit_ofBit _).symm),
        Action.toBit_injective ((by omega : a_q.toBit = c.1 % 2).trans
          (Action.toBit_ofBit _).symm)⟩, ?_⟩
      rintro ⟨rfl, rfl⟩; rw [Action.toBit_ofBit, Action.toBit_ofBit]; omega
    simp_rw [hiff, ite_and]; simp
  · refine Finset.sum_eq_zero fun a_p _ ↦ Finset.sum_eq_zero fun a_q _ ↦ ?_
    split_ifs with h
    · exfalso; have hv := congrArg Fin.val h; rw [val_shiftAppendTwo hN] at hv
      have := a_p.toBit_lt_two; have := a_q.toBit_lt_two; exact hdiv (by omega)
    · rfl
/-- Every row of `transitionMatrix N p q` sums to `1` for all `p, q` and all `N`. -/
@[simp] theorem sum_transitionMatrix_row (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ)
    (i : Fin (2 ^ (2 * N))) : (∑ j : Fin (2 ^ (2 * N)), transitionMatrix N p q i j) = 1 := by
  simp_rw [transitionMatrix_apply]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a_p; rw [Finset.sum_comm]
  simp [← Finset.mul_sum]
@[simp] theorem transitionMatrix_mulVec_one (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) :
    transitionMatrix N p q *ᵥ 1 = 1 := by ext i; simp [Matrix.mulVec, dotProduct]
theorem transitionMatrix_nonneg {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsValidStrategy N p) (hq : IsValidStrategy N q) (i j : Fin (2 ^ (2 * N))) :
    0 ≤ transitionMatrix N p q i j := by
  rw [transitionMatrix_apply]
  refine Finset.sum_nonneg fun a_p _ ↦ Finset.sum_nonneg fun a_q _ ↦ ?_
  split_ifs
  · exact mul_nonneg (Action.probFactor_nonneg (hp i) a_p) (Action.probFactor_nonneg (hq _) a_q)
  · exact le_rfl
theorem transitionMatrix_le_one {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsValidStrategy N p) (hq : IsValidStrategy N q) (i j : Fin (2 ^ (2 * N))) :
    transitionMatrix N p q i j ≤ 1 := by
  linarith [sum_transitionMatrix_row N p q i,
    Finset.single_le_sum (fun k _ ↦ transitionMatrix_nonneg hp hq i k) (Finset.mem_univ j)]
/-- For valid strategies `p, q`, `transitionMatrix N p q` belongs to Mathlib's
`Matrix.rowStochastic` submonoid. -/
theorem transitionMatrix_mem_rowStochastic {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsValidStrategy N p) (hq : IsValidStrategy N q) :
    transitionMatrix N p q ∈ Matrix.rowStochastic ℝ (Fin (2 ^ (2 * N))) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨transitionMatrix_nonneg hp hq, sum_transitionMatrix_row N p q⟩
/-- Explicit `4 × 4` transition matrix for memory `N = 1`. -/
theorem transitionMatrix_one (p q : Fin 4 → ℝ) :
    transitionMatrix 1 p q =
      !![p 0 * q 0, p 0 * (1 - q 0), (1 - p 0) * q 1, (1 - p 0) * (1 - q 1);
         p 1 * q 2, p 1 * (1 - q 2), (1 - p 1) * q 3, (1 - p 1) * (1 - q 3);
         p 2 * q 0, p 2 * (1 - q 0), (1 - p 2) * q 1, (1 - p 2) * (1 - q 1);
         p 3 * q 2, p 3 * (1 - q 2), (1 - p 3) * q 3, (1 - p 3) * (1 - q 3)] := by
  ext r c; rw [transitionMatrix_apply_of_pos Nat.one_pos]
  fin_cases r <;> fin_cases c <;>
    simp [shiftAppendOne, Action.ofBit, Action.probFactor, Action.toBit]
/-- Counterexample to the printed entry `(4, 2)` of Eq. (2.5) (`p_{DC}(1 - q_{DC})` in place of
`p_{DD}(1 - q_{DC})`): for strictly stochastic `p, q` with `p 2 ≠ p 3`, row 4 fails to sum to `1`.
-/
theorem paperEq25_row4_sum_ne_one :
    let p : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 4, 3 / 4]
    let q : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    IsStrictlyStochastic 1 p ∧ IsStrictlyStochastic 1 q ∧
      p 3 * q 2 + p 2 * (1 - q 2) + (1 - p 3) * q 3 + (1 - p 3) * (1 - q 3) ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isStrictlyStochastic_iff]; intro i; fin_cases i <;> norm_num
  · rw [isStrictlyStochastic_iff]; intro i; fin_cases i <;> norm_num
  · norm_num

/-! #### Recursive `16 × 4` four-diagonal block decomposition -/
/-- Row index in the `v`-th horizontal quarter-slice (`v : Fin 4`) of `transitionMatrix M`. -/
def sliceRowIndex {M : ℕ} (hM : 1 ≤ M) (v : Fin 4) (k : Fin (2 ^ (2 * (M - 1)))) :
    Fin (2 ^ (2 * M)) :=
  ⟨v.1 * 2 ^ (2 * (M - 1)) + k.1, by
    rw [(congrArg (fun x ↦ 2 ^ (2 * x)) (Nat.sub_add_cancel hM).symm).trans
      (pow_two_mul_succ (M - 1))]; exact block4_lt v k⟩
/-- Column index in the `w`-th vertical block (`w : Fin 4`) of `transitionMatrix (M + 1)`. -/
def blockColIndex (M : ℕ) (w : Fin 4) (c : Fin (2 ^ (2 * M))) : Fin (2 ^ (2 * (M + 1))) :=
  ⟨w.1 * 2 ^ (2 * M) + c.1, by rw [pow_two_mul_succ]; exact block4_lt w c⟩
/-- Row index in the `(u, v)`-th horizontal block (`u, v : Fin 4`) of `transitionMatrix (M + 1)`. -/
def blockRowIndex {M : ℕ} (hM : 1 ≤ M) (u v : Fin 4) (k : Fin (2 ^ (2 * (M - 1)))) :
    Fin (2 ^ (2 * (M + 1))) := blockColIndex M u (sliceRowIndex hM v k)
/-- Prepending a two-action pair `u : Fin 4` (`CC, CD, DC, DD`) to a memory-`M` strategy index. -/
def prependPairStrategy (M : ℕ) (p : Fin (2 ^ (2 * (M + 1))) → ℝ) (u : Fin 4) :
    Fin (2 ^ (2 * M)) → ℝ := fun i ↦ p (blockColIndex M u i)
/-- Underlying natural value of `sliceRowIndex`. -/
theorem val_sliceRowIndex {M : ℕ} (hM : 1 ≤ M) (v : Fin 4) (k : Fin (2 ^ (2 * (M - 1)))) :
    (sliceRowIndex hM v k).1 = v.1 * 2 ^ (2 * (M - 1)) + k.1 := by rfl
/-- Underlying natural value of `blockColIndex`. -/
theorem val_blockColIndex (M : ℕ) (w : Fin 4) (c : Fin (2 ^ (2 * M))) :
    (blockColIndex M w c).1 = w.1 * 2 ^ (2 * M) + c.1 := by rfl
/-- Underlying natural value of `blockRowIndex`. -/
theorem val_blockRowIndex {M : ℕ} (hM : 1 ≤ M) (u v : Fin 4) (k : Fin (2 ^ (2 * (M - 1)))) :
    (blockRowIndex hM u v k).1 = u.1 * 2 ^ (2 * M) + (v.1 * 2 ^ (2 * (M - 1)) + k.1) := by rfl
/-- Evaluation of `prependPairStrategy` at a memory-`M` state index. -/
theorem prependPairStrategy_apply (M : ℕ) (p : Fin (2 ^ (2 * (M + 1))) → ℝ) (u : Fin 4)
    (i : Fin (2 ^ (2 * M))) :
    prependPairStrategy M p u i = p (blockColIndex M u i) := by rfl
/-- Four-diagonal `16 × 4` block decomposition of `transitionMatrix (M + 1)` (`1 ≤ M`):
horizontal row block `(u, v)` and vertical column block `w` vanish for `w ≠ v`, and for `w = v`
equal the `v`-th quarter-slice of `transitionMatrix M` with `u = (b₁, b₂)` prepended to `p`'s
history and `(b₂, j₁)` (`2 * (u % 2) + v / 2`) prepended to `q`'s history. -/
theorem transitionMatrix_succ_block {M : ℕ} (hM : 1 ≤ M) (p q : Fin (2 ^ (2 * (M + 1))) → ℝ)
    (u v w : Fin 4) (k : Fin (2 ^ (2 * (M - 1)))) (c : Fin (2 ^ (2 * M))) :
    transitionMatrix (M + 1) p q (blockRowIndex hM u v k) (blockColIndex M w c) =
      if w = v then transitionMatrix M (prependPairStrategy M p u)
        (prependPairStrategy M q ⟨2 * (u.1 % 2) + v.1 / 2, by omega⟩) (sliceRowIndex hM v k) c
      else 0 := by
  have hMpos : 0 < M := by omega
  have hM1pos : 0 < M + 1 := by omega
  rw [transitionMatrix_apply_of_pos hM1pos, transitionMatrix_apply_of_pos hMpos]
  let P := 2 ^ (2 * (M - 1))
  have hpowM : 2 ^ (2 * M) = 4 * P :=
    (congrArg (fun x ↦ 2 ^ (2 * x)) (Nat.sub_add_cancel hM).symm).trans (pow_two_mul_succ (M - 1))
  have hr_mod : (blockRowIndex hM u v k).1 % 2 ^ (2 * (M + 1) - 2) = v.1 * P + k.1 := by
    simp only [blockRowIndex, blockColIndex, sliceRowIndex]
    change (u.1 * 2 ^ (2 * M) + (v.1 * P + k.1)) % 2 ^ (2 * M) = v.1 * P + k.1
    rw [add_comm (u.1 * _), Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (hpowM.symm ▸ block4_lt v k)
  have hc_div : (blockColIndex M w c).1 / 4 = w.1 * P + c.1 / 4 := by
    simp only [blockColIndex, hpowM]
    rw [show w.1 * (4 * P) + c.1 = c.1 + (w.1 * P) * 4 by ring,
      Nat.add_mul_div_right _ _ (by decide), add_comm]
  have hc_div_lt : c.1 / 4 < P := Nat.div_lt_of_lt_mul (by linarith [c.2])
  have hslice_mod : (sliceRowIndex hM v k).1 % 2 ^ (2 * M - 2) = k.1 := by
    simp only [sliceRowIndex, show 2 * M - 2 = 2 * (M - 1) by omega]
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
  rw [hr_mod, hc_div, hslice_mod]
  by_cases hwv : w = v
  · subst hwv; simp only [↓reduceIte, add_left_cancel_iff]
    by_cases hck : c.1 / 4 = k.1
    · simp only [hck, ↓reduceIte]
      have hc_div2 : Action.ofBit ((blockColIndex M w c).1 / 2) = Action.ofBit (c.1 / 2) := by
        simp only [blockColIndex, hpowM]; rw [show w.1 * (4 * P) + c.1 = c.1 + (2 * (w.1 * P)) * 2
          by ring, Nat.add_mul_div_right _ _ (by decide), Action.ofBit_add_two_mul]
      have hc_bit : Action.ofBit (blockColIndex M w c).1 = Action.ofBit c.1 := by
        simp only [blockColIndex, hpowM]
        rw [show w.1 * (4 * P) + c.1 = c.1 + 2 * (2 * w.1 * P) by ring, Action.ofBit_add_two_mul]
      rw [hc_div2, hc_bit]; set a_p := Action.ofBit (c.1 / 2)
      have hqEq : shiftAppendOne (M + 1) (blockRowIndex hM u w k) a_p = blockColIndex M
          ⟨2 * (u.1 % 2) + w.1 / 2, by omega⟩ (shiftAppendOne M (sliceRowIndex hM w k) a_p) := by
        ext; rw [val_shiftAppendOne hM1pos]
        simp only [blockColIndex, val_shiftAppendOne hMpos, blockRowIndex, sliceRowIndex]
        have hpow1 : 2 ^ (2 * (M + 1) - 1) = 8 * P := by
          calc 2 ^ (2 * (M + 1) - 1) = 2 ^ (2 * (M - 1) + 3) := congrArg (2 ^ ·) (by omega)
            _ = 8 * P := by rw [pow_add]; ring
        rw [hpowM, hpow1, (congrArg (2 ^ ·) (by omega : 2 * M - 1 = 2 * (M - 1) + 1)).trans
          (pow_succ' _ _)]
        have hu_split : u.1 = 2 * (u.1 / 2) + u.1 % 2 := (Nat.div_add_mod u.1 2).symm
        have hw_split : w.1 = 2 * (w.1 / 2) + w.1 % 2 := (Nat.div_add_mod w.1 2).symm
        have hk_lt : k.1 < P := k.2
        have hlt1 : (u.1 % 2) * (4 * P) + (w.1 * P + k.1) < 8 * P := by
          have hwk : w.1 * P + k.1 < 4 * P := block4_lt w k
          linarith [Nat.mul_le_mul_right (4 * P) (show u.1 % 2 ≤ 1 by omega)]
        have hlt2 : (w.1 % 2) * P + k.1 < 2 * P := by
          linarith [Nat.mul_le_mul_right P (show w.1 % 2 ≤ 1 by omega)]
        rw [show (u.1 * (4 * P) + (w.1 * P + k.1)) % (8 * P) =
            (u.1 % 2) * (4 * P) + (w.1 * P + k.1) by
          rw [show u.1 * (4 * P) + (w.1 * P + k.1) =
              ((u.1 % 2) * (4 * P) + (w.1 * P + k.1)) + (u.1 / 2) * (8 * P) by
            conv_lhs => rw [hu_split]
            ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]]
        rw [show (w.1 * P + k.1) % (2 * P) = (w.1 % 2) * P + k.1 by
          rw [show w.1 * P + k.1 = ((w.1 % 2) * P + k.1) + (w.1 / 2) * (2 * P) by
            conv_lhs => rw [hw_split]
            ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]]
        conv_lhs => rw [hw_split]
        ring
      rw [hqEq]; rfl
    · simp [hck]
  · simp only [hwv, ↓reduceIte, ite_eq_right_iff]; intro hdiv_eq; exfalso
    have hk_lt : k.1 < P := k.2
    rcases lt_trichotomy w.1 v.1 with hlt | heq | hgt
    · have hle := Nat.mul_le_mul_right P hlt; rw [Nat.succ_mul] at hle; omega
    · exact hwv (Fin.ext heq)
    · have hle := Nat.mul_le_mul_right P hgt; rw [Nat.succ_mul] at hle; omega

/-! #### Strict positivity of `M^N` and pure constant-column products -/
private def partialShiftHistory {N : ℕ} (h₀ hTarget : Fin (2 * N) → Action) (m : ℕ)
    (hm : m ≤ 2 * N) : Fin (2 * N) → Action := fun idx ↦
  if hlt : idx.1 + m < 2 * N then h₀ ⟨idx.1 + m, hlt⟩ else hTarget ⟨idx.1 + m - 2 * N, by omega⟩
private lemma partialShiftHistory_zero {N : ℕ} (h₀ hTarget : Fin (2 * N) → Action) :
    partialShiftHistory h₀ hTarget 0 (Nat.zero_le _) = h₀ := by
  funext idx; simp [partialShiftHistory]
private lemma partialShiftHistory_full {N : ℕ} (h₀ hTarget : Fin (2 * N) → Action) :
    partialShiftHistory h₀ hTarget (2 * N) le_rfl = hTarget := by
  funext idx; simp [partialShiftHistory, show ¬ (idx.1 + 2 * N < 2 * N) by omega]
private lemma shiftHistoryOne_partialShiftHistory {N : ℕ} (h₀ hTarget : Fin (2 * N) → Action)
    {m : ℕ} (hm : m < 2 * N) :
    shiftHistoryOne N (partialShiftHistory h₀ hTarget m (Nat.le_of_lt hm)) (hTarget ⟨m, hm⟩) =
      partialShiftHistory h₀ hTarget (m + 1) hm := by
  funext idx; by_cases h1 : idx.1 + 1 < 2 * N
  · simp only [shiftHistoryOne, h1, ↓reduceDIte]; by_cases h2 : idx.1 + 1 + m < 2 * N
    · simp only [partialShiftHistory, h2, show idx.1 + (m + 1) < 2 * N by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · simp only [partialShiftHistory, h2, show ¬ (idx.1 + (m + 1) < 2 * N) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  · simp only [shiftHistoryOne, partialShiftHistory, h1,
      show ¬ (idx.1 + (m + 1) < 2 * N) by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
private lemma shiftAppendTwo_partialShift {N : ℕ} (hN : 0 < N) (h₀ hTarget : Fin (2 * N) → Action)
    {t : ℕ} (ht : t < N) :
    shiftAppendTwo N (historyEquiv N (partialShiftHistory h₀ hTarget (2 * t) (by omega)))
      (hTarget ⟨2 * t, by omega⟩) (hTarget ⟨2 * t + 1, by omega⟩) =
      historyEquiv N (partialShiftHistory h₀ hTarget (2 * (t + 1)) (by omega)) := by
  rw [← shiftAppendOne_shiftAppendOne hN, ← historyEquiv_shiftHistoryOne hN,
    shiftHistoryOne_partialShiftHistory h₀ hTarget (by omega), ← historyEquiv_shiftHistoryOne hN,
    shiftHistoryOne_partialShiftHistory h₀ hTarget (by omega)]
  have : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  congr 2
private lemma pow_transitionMatrix_nonneg {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsValidStrategy N p) (hq : IsValidStrategy N q) :
    ∀ (t : ℕ) (i j : Fin (2 ^ (2 * N))), 0 ≤ ((transitionMatrix N p q) ^ t) i j
  | 0, i, j => by by_cases hij : i = j <;> simp [hij]
  | t + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_transitionMatrix_nonneg hp hq t i k) (transitionMatrix_nonneg hp hq k j)
/-- For `0 < N` and strictly stochastic strategies `p, q ∈ (0, 1)^(2^(2N))`, every entry of
`(transitionMatrix N p q) ^ N` is strictly positive. -/
theorem transitionMatrix_pow_pos {N : ℕ} (hN : 0 < N) {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) (hq : IsStrictlyStochastic N q) (i j : Fin (2 ^ (2 * N))) :
    0 < ((transitionMatrix N p q) ^ N) i j := by
  let h₀ := (historyEquiv N).symm i; let hTarget := (historyEquiv N).symm j
  suffices ∀ (t : ℕ) (ht : t ≤ N), 0 < ((transitionMatrix N p q) ^ t) i
      (historyEquiv N (partialShiftHistory h₀ hTarget (2 * t) (by omega))) by
    have hfull := this N le_rfl
    rw [partialShiftHistory_full, Equiv.apply_symm_apply] at hfull; exact hfull
  intro t ht; induction t with
  | zero => simp [partialShiftHistory_zero, h₀]
  | succ t ih =>
    have htlt : t < N := Nat.lt_of_succ_le ht
    let r_t := historyEquiv N (partialShiftHistory h₀ hTarget (2 * t) (by omega))
    let r_next := historyEquiv N (partialShiftHistory h₀ hTarget (2 * (t + 1)) (by omega))
    let a_p := hTarget ⟨2 * t, by omega⟩; let a_q := hTarget ⟨2 * t + 1, by omega⟩
    have hstep : shiftAppendTwo N r_t a_p a_q = r_next :=
      shiftAppendTwo_partialShift hN h₀ hTarget htlt
    let cell : Action → Action → ℝ := fun x y ↦ if shiftAppendTwo N r_t x y = r_next then
      Action.probFactor (p r_t) x * Action.probFactor (q (shiftAppendOne N r_t x)) y else 0
    have hcell_nonneg : ∀ x y, 0 ≤ cell x y := fun x y ↦ by
      simp only [cell]; split_ifs
      · exact mul_nonneg (Action.probFactor_nonneg (hp.isValidStrategy _) _)
          (Action.probFactor_nonneg (hq.isValidStrategy _) _)
      · exact le_rfl
    have hMpos : 0 < transitionMatrix N p q r_t r_next := by
      have hpos : 0 < cell a_p a_q := by
        simp only [cell, hstep, ↓reduceIte]
        exact mul_pos (Action.probFactor_pos (hp r_t) a_p) (Action.probFactor_pos (hq _) a_q)
      rw [transitionMatrix_apply]
      exact lt_of_lt_of_le hpos ((Finset.single_le_sum (fun y _ ↦ hcell_nonneg a_p y)
        (Finset.mem_univ a_q)).trans (Finset.single_le_sum
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hcell_nonneg x y) (Finset.mem_univ a_p)))
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (ih (Nat.le_of_lt htlt)) hMpos) (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (pow_transitionMatrix_nonneg hp.isValidStrategy hq.isValidStrategy
        t i k) (transitionMatrix_nonneg hp.isValidStrategy hq.isValidStrategy k r_next))
      (Finset.mem_univ r_t))
private def constActionStrategy (N : ℕ) (a : Action) : Fin (2 ^ (2 * N)) → ℝ :=
  fun _ ↦ if a = .C then 1 else 0
private lemma isValidStrategy_constActionStrategy (N : ℕ) (a : Action) :
    IsValidStrategy N (constActionStrategy N a) := fun _ ↦ by cases a <;> simp [constActionStrategy]
private lemma probFactor_constActionStrategy (N : ℕ) (a b : Action) (i : Fin (2 ^ (2 * N))) :
    Action.probFactor (constActionStrategy N a i) b = if b = a then 1 else 0 := by
  cases a <;> cases b <;> simp [constActionStrategy, Action.probFactor]
private def detStepMatrix {α : Type*} [DecidableEq α] (g : α → α) : Matrix α α ℝ :=
  Matrix.of fun r c ↦ if c = g r then 1 else 0
private lemma detStepMatrix_mul {α : Type*} [Fintype α] [DecidableEq α] (g₁ g₂ : α → α) :
    detStepMatrix g₁ * detStepMatrix g₂ = detStepMatrix (g₂ ∘ g₁) := by
  ext r c; simp only [detStepMatrix, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g₁ r)]; · simp
  · intro j _ hj; simp [hj]
  · intro habs; exact absurd (Finset.mem_univ _) habs
private def evalStepList {α : Type*} : List (α → α) → α → α
  | [], x => x | g :: gs, x => evalStepList gs (g x)
private lemma list_prod_map_detStepMatrix {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (gs : List (α → α)), (gs.map detStepMatrix).prod = detStepMatrix (evalStepList gs)
  | [] => by ext r c; simp [detStepMatrix, evalStepList, Matrix.one_apply, eq_comm]
  | g :: gs => by
    rw [List.map_cons, List.prod_cons, list_prod_map_detStepMatrix gs, detStepMatrix_mul]; rfl
private lemma transitionMatrix_constActionStrategy (N : ℕ) (a_p a_q : Action) :
    transitionMatrix N (constActionStrategy N a_p) (constActionStrategy N a_q) =
      detStepMatrix (fun r ↦ shiftAppendTwo N r a_p a_q) := by
  ext r c; simp only [transitionMatrix_apply, probFactor_constActionStrategy, detStepMatrix,
    Matrix.of_apply, Action.sum_univ]; cases a_p <;> cases a_q <;> simp [eq_comm]
/-- For `0 < N` and any target state `s`, there exist `N` pairs of valid pure constant strategies
whose transition matrices multiply to the matrix with `1` in column `s` and `0` elsewhere. -/
theorem exists_validStrategy_prod_eq_constCol {N : ℕ} (hN : 0 < N) (s : Fin (2 ^ (2 * N))) :
    ∃ (ps qs : Fin N → Fin (2 ^ (2 * N)) → ℝ),
      (∀ k, IsValidStrategy N (ps k)) ∧ (∀ k, IsValidStrategy N (qs k)) ∧
      (List.ofFn fun k ↦ transitionMatrix N (ps k) (qs k)).prod =
        Matrix.of fun _ j ↦ if j = s then 1 else 0 := by
  let hTarget := (historyEquiv N).symm s
  refine ⟨fun k ↦ constActionStrategy N (hTarget ⟨2 * k.1, by omega⟩),
    fun k ↦ constActionStrategy N (hTarget ⟨2 * k.1 + 1, by omega⟩),
    fun _ ↦ isValidStrategy_constActionStrategy N _,
    fun _ ↦ isValidStrategy_constActionStrategy N _, ?_⟩
  let stepFn : Fin N → Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N)) :=
    fun k r ↦ shiftAppendTwo N r (hTarget ⟨2 * k.1, by omega⟩) (hTarget ⟨2 * k.1 + 1, by omega⟩)
  rw [show (List.ofFn fun k : Fin N ↦ transitionMatrix N
      (constActionStrategy N (hTarget ⟨2 * k.1, by omega⟩))
      (constActionStrategy N (hTarget ⟨2 * k.1 + 1, by omega⟩))) =
      (List.ofFn stepFn).map detStepMatrix by
    rw [List.map_ofFn]; congr 1; funext k; exact transitionMatrix_constActionStrategy N _ _,
    list_prod_map_detStepMatrix]
  suffices ∀ (r₀ : Fin (2 ^ (2 * N))), evalStepList (List.ofFn stepFn) r₀ = s by
    ext i j; simp [detStepMatrix, this i]
  intro r₀; let h₀ := (historyEquiv N).symm r₀
  have hsuff : ∀ (d m : ℕ) (hdm : d + m = N),
      evalStepList (List.ofFn fun k : Fin d ↦ stepFn ⟨m + k.1, by omega⟩)
        (historyEquiv N (partialShiftHistory h₀ hTarget (2 * m) (by omega))) = s := by
    intro d; induction d with
    | zero =>
      intro m hdm; simp only [zero_add] at hdm; subst hdm
      simp [evalStepList, partialShiftHistory_full, hTarget]
    | succ d ih =>
      intro m hdm; have hmlt : m < N := by omega
      rw [show (List.ofFn fun k : Fin (d + 1) ↦ stepFn ⟨m + k.1, by omega⟩) =
          stepFn ⟨m, hmlt⟩ :: List.ofFn fun k : Fin d ↦ stepFn ⟨(m + 1) + k.1, by omega⟩ by
        rw [List.ofFn_succ]; simp only [Fin.val_zero, add_zero, Fin.val_succ]
        congr 2; funext k; congr 1; ext; dsimp; omega, evalStepList]
      dsimp only [stepFn]; rw [shiftAppendTwo_partialShift hN h₀ hTarget hmlt]
      exact ih (m + 1) (by omega)
  simpa [partialShiftHistory_zero, h₀] using hsuff N 0 (Nat.add_zero N)

/-! ### Stationary distribution, determinant payoff formula, and adaptive dynamics -/
/-- Numerator matrix `\mathbf{M}_N^1(\mathbf{p}, \mathbf{q}, \mathbf{f})` obtained from
`transitionMatrix N p q - 1` by replacing the last column with `f`. -/
def payoffDetNum (N : ℕ) (p q f : Fin (2 ^ (2 * N)) → ℝ) :
    Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  (transitionMatrix N p q - 1).updateCol (lastState N) f
/-- Denominator matrix `\mathbf{M}_N^2(\mathbf{p}, \mathbf{q})` obtained from
`transitionMatrix N p q - 1` by replacing the last column with `1`. -/
def payoffDetDen (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) :
    Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ := payoffDetNum N p q 1
/-- Stationary distribution `\nu_N(\mathbf{p}, \mathbf{q})`. -/
noncomputable def stationaryDist (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) : Fin (2 ^ (2 * N)) → ℝ :=
  (payoffDetDen N p q)ᵀ⁻¹ *ᵥ Pi.single (lastState N) 1
/-- Expected stage payoff `A(\mathbf{p}, \mathbf{q}) = \langle \nu_N, \mathbf{f} \rangle`. -/
noncomputable def expectedPayoff (N : ℕ) (p q f : Fin (2 ^ (2 * N)) → ℝ) : ℝ :=
  dotProduct (stationaryDist N p q) f
theorem payoffDetNum_def (N : ℕ) (p q f : Fin (2 ^ (2 * N)) → ℝ) :
    payoffDetNum N p q f = (transitionMatrix N p q - 1).updateCol (lastState N) f := by rfl
theorem payoffDetDen_def (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) :
    payoffDetDen N p q = payoffDetNum N p q 1 := by rfl
theorem stationaryDist_def (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) :
    stationaryDist N p q = (payoffDetDen N p q)ᵀ⁻¹ *ᵥ Pi.single (lastState N) 1 := by rfl
theorem expectedPayoff_def (N : ℕ) (p q f : Fin (2 ^ (2 * N)) → ℝ) :
    expectedPayoff N p q f = dotProduct (stationaryDist N p q) f := by rfl
@[simp] theorem payoffDetDen_updateCol_lastState (N : ℕ) (p q f : Fin (2 ^ (2 * N)) → ℝ) :
    (payoffDetDen N p q).updateCol (lastState N) f = payoffDetNum N p q f := by
  ext i j; simp only [payoffDetDen, payoffDetNum, Matrix.updateCol_apply]; split_ifs <;> rfl
private lemma sum_transitionMatrix_pow_row (N : ℕ) (p q : Fin (2 ^ (2 * N)) → ℝ) :
    ∀ (t : ℕ) (i : Fin (2 ^ (2 * N))), (∑ j, ((transitionMatrix N p q) ^ t) i j) = 1
  | 0, i => by simp [Matrix.one_apply]
  | t + 1, i => by
    have hmul : ((transitionMatrix N p q) ^ (t + 1)) *ᵥ 1 = 1 := by
      rw [pow_succ, ← Matrix.mulVec_mulVec, transitionMatrix_mulVec_one]
      ext k; simpa [Matrix.mulVec, dotProduct] using sum_transitionMatrix_pow_row N p q t k
    simpa [Matrix.mulVec, dotProduct] using congr_fun hmul i
/-- For `0 < N` and strictly stochastic `p, q`, `ker ((M - 1) *ᵥ ·)` consists of constants. -/
theorem ker_transitionMatrix_sub_one {N : ℕ} (hN : 0 < N) {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) (hq : IsStrictlyStochastic N q) (v : Fin (2 ^ (2 * N)) → ℝ) :
    (transitionMatrix N p q - 1) *ᵥ v = 0 ↔ ∃ c : ℝ, v = Function.const _ c := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    have hpow : ∀ t : ℕ, ((transitionMatrix N p q) ^ t) *ᵥ v = v := fun t ↦ by
      induction t with | zero => simp | succ t ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
    obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    refine ⟨v i_max, funext fun j ↦ ?_⟩
    have hrow : (∑ k, ((transitionMatrix N p q) ^ N) i_max k * v k) = v i_max :=
      congr_fun (hpow N) i_max
    have hsum_zero : (∑ k, ((transitionMatrix N p q) ^ N) i_max k * (v i_max - v k)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_transitionMatrix_pow_row, one_mul]; linarith
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (le_of_lt (transitionMatrix_pow_pos hN hp hq i_max k))
        (sub_nonneg.mpr (hmax k (Finset.mem_univ k)))).mp hsum_zero j (Finset.mem_univ j)) with
      h0 | h0
    · linarith [transitionMatrix_pow_pos hN hp hq i_max j]
    · change v j = v i_max; linarith
  · rintro ⟨c, rfl⟩
    rw [show Function.const (Fin (2 ^ (2 * N))) c = c • (1 : Fin (2 ^ (2 * N)) → ℝ) by ext; simp,
      Matrix.mulVec_smul, Matrix.sub_mulVec, transitionMatrix_mulVec_one, Matrix.one_mulVec,
      sub_self, smul_zero]
/-- For `0 < N` and strictly stochastic strategies `p, q`, `(payoffDetDen N p q).det ≠ 0`. -/
theorem payoffDetDen_det_ne_zero {N : ℕ} (hN : 0 < N) {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) (hq : IsStrictlyStochastic N q) :
    (payoffDetDen N p q).det ≠ 0 := by
  intro hdet0; obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let last := lastState N; let u' : Fin (2 ^ (2 * N)) → ℝ := Function.update u last 0
  have hrel : ∀ i, ((transitionMatrix N p q - 1) *ᵥ u') i + u last = 0 := fun i ↦ by
    have hi0 : (payoffDetDen N p q *ᵥ u) i = 0 := congr_fun hu0 i
    have hdiff : (payoffDetDen N p q *ᵥ u) i - ((transitionMatrix N p q - 1) *ᵥ u') i = u last := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single last]; · simp [payoffDetDen, payoffDetNum, u', last]
      · intro j _ hj; dsimp only [u']
        rw [payoffDetDen, payoffDetNum, Matrix.updateCol_ne hj, Function.update_of_ne hj, sub_self]
      · intro habs; exact absurd (Finset.mem_univ last) habs
    linarith
  have hMu' : ∀ i, (transitionMatrix N p q *ᵥ u') i = u' i - u last := fun i ↦ by
    have h := hrel i; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h; linarith
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ u' Finset.univ_nonempty
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ u' Finset.univ_nonempty
  have hulast_nonneg : 0 ≤ u last := by
    have hle : (∑ j, transitionMatrix N p q i_max j * u' j) ≤ u' i_max :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j))
        (transitionMatrix_nonneg hp.isValidStrategy hq.isValidStrategy i_max j)).trans_eq
        (by rw [← Finset.sum_mul, sum_transitionMatrix_row, one_mul])
    linarith [hMu' i_max, show (transitionMatrix N p q *ᵥ u') i_max =
      ∑ j, transitionMatrix N p q i_max j * u' j from rfl]
  have hulast_nonpos : u last ≤ 0 := by
    have hge : u' i_min ≤ ∑ j, transitionMatrix N p q i_min j * u' j :=
      (show u' i_min = ∑ j, transitionMatrix N p q i_min j * u' i_min by
        rw [← Finset.sum_mul, sum_transitionMatrix_row, one_mul]).trans_le
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hmin j (Finset.mem_univ j))
          (transitionMatrix_nonneg hp.isValidStrategy hq.isValidStrategy i_min j))
    linarith [hMu' i_min, show (transitionMatrix N p q *ᵥ u') i_min =
      ∑ j, transitionMatrix N p q i_min j * u' j from rfl]
  have hulast_zero : u last = 0 := le_antisymm hulast_nonpos hulast_nonneg
  obtain ⟨c, hc⟩ := (ker_transitionMatrix_sub_one hN hp hq u').mp
    (funext fun i ↦ by simp only [Pi.zero_apply]; linarith [hrel i])
  have hc0 : c = 0 := by
    have hlast0 : u' last = 0 := Function.update_self last 0 u; rw [hc] at hlast0; exact hlast0
  have hu'_zero : u' = 0 := by rw [hc, hc0]; rfl
  apply hu_ne; funext j; by_cases hj : j = last
  · rw [hj]; exact hulast_zero
  · simpa [u', hj] using congr_fun hu'_zero j
/-- Whenever `(payoffDetDen N p q).det ≠ 0`, `stationaryDist N p q` sums to `1`. -/
theorem stationaryDist_sum_eq_one {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hdet : (payoffDetDen N p q).det ≠ 0) : (∑ i, stationaryDist N p q i) = 1 := by
  have hUnitT : IsUnit (payoffDetDen N p q)ᵀ.det := by rw [Matrix.det_transpose]; exact hdet.isUnit
  have hAT : (payoffDetDen N p q)ᵀ *ᵥ stationaryDist N p q = Pi.single (lastState N) 1 := by
    rw [stationaryDist, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnitT, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct, payoffDetDen, payoffDetNum] using congr_fun hAT (lastState N)
/-- Whenever `(payoffDetDen N p q).det ≠ 0`, `stationaryDist N p q` is a left eigenvector of
`transitionMatrix N p q` with eigenvalue `1`. -/
theorem stationaryDist_vecMul_transitionMatrix {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hdet : (payoffDetDen N p q).det ≠ 0) :
    Matrix.vecMul (stationaryDist N p q) (transitionMatrix N p q) = stationaryDist N p q := by
  let ν := stationaryDist N p q; let M := transitionMatrix N p q
  have hUnitT : IsUnit (payoffDetDen N p q)ᵀ.det := by rw [Matrix.det_transpose]; exact hdet.isUnit
  have hAT : (payoffDetDen N p q)ᵀ *ᵥ ν = Pi.single (lastState N) 1 := by
    dsimp only [ν]; rw [stationaryDist_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnitT,
      Matrix.one_mulVec]
  have hne_last : ∀ j ≠ lastState N, (∑ i, (M - 1) i j * ν i) = 0 := fun j hj ↦ by
    simpa [Matrix.mulVec, dotProduct, payoffDetDen, payoffDetNum, Matrix.updateCol_ne hj, hj]
      using congr_fun hAT j
  have hsum_all : (∑ j, ∑ i, (M - 1) i j * ν i) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Finset.sum_mul]
    rw [show (∑ j, (M - 1) i j) = 0 by simp [M, Matrix.sub_apply, Matrix.one_apply,
      Finset.sum_sub_distrib, sum_transitionMatrix_row], zero_mul]
  have hlast : (∑ i, (M - 1) i (lastState N) * ν i) = 0 := by
    linarith [Finset.sum_eq_single (lastState N) (fun j _ hj ↦ hne_last j hj)
      fun habs ↦ absurd (Finset.mem_univ _) habs]
  funext j; have hall : (∑ i, (M - 1) i j * ν i) = 0 := by
    by_cases hj : j = lastState N; · subst hj; exact hlast
    · exact hne_last j hj
  have hvec : (Matrix.vecMul ν M) j - ν j = ∑ i, (M - 1) i j * ν i := by
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply]
    conv_lhs => rhs; rw [show ν j = ∑ i, ν i * (if i = j then 1 else 0) by simp]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith
/-- Uniqueness of `stationaryDist N p q` as normalized left eigenvector when `det ≠ 0`. -/
theorem stationaryDist_unique {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hdet : (payoffDetDen N p q).det ≠ 0) (μ : Fin (2 ^ (2 * N)) → ℝ) :
    (Matrix.vecMul μ (transitionMatrix N p q) = μ ∧ (∑ i, μ i) = 1) ↔
      μ = stationaryDist N p q := by
  refine ⟨fun ⟨hvec, hsum⟩ ↦ ?_, fun h ↦ h ▸ ⟨stationaryDist_vecMul_transitionMatrix hdet,
    stationaryDist_sum_eq_one hdet⟩⟩
  have hUnitT : IsUnit (payoffDetDen N p q)ᵀ.det := by rw [Matrix.det_transpose]; exact hdet.isUnit
  have hAT : (payoffDetDen N p q)ᵀ *ᵥ μ = Pi.single (lastState N) 1 := by
    funext j; by_cases hj : j = lastState N
    · subst hj; simpa [Matrix.mulVec, dotProduct, payoffDetDen, payoffDetNum] using hsum
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, payoffDetDen, payoffDetNum,
        Matrix.updateCol_ne hj, Pi.single_eq_of_ne hj, Matrix.sub_apply, Matrix.one_apply]
      have hrew : (∑ i, (transitionMatrix N p q i j - if i = j then 1 else 0) * μ i) =
          (Matrix.vecMul μ (transitionMatrix N p q)) j - μ j := by
        simp only [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]; congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        · simp
      linarith [congr_fun hvec j]
  calc μ = ((payoffDetDen N p q)ᵀ⁻¹ * (payoffDetDen N p q)ᵀ) *ᵥ μ := by
        rw [Matrix.nonsing_inv_mul _ hUnitT, Matrix.one_mulVec]
    _ = stationaryDist N p q := by rw [← Matrix.mulVec_mulVec, hAT, stationaryDist]
/-- For `0 < N` and strictly stochastic `p, q`, `0 < stationaryDist N p q i`. -/
theorem stationaryDist_pos {N : ℕ} (hN : 0 < N) {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) (hq : IsStrictlyStochastic N q) (i : Fin (2 ^ (2 * N))) :
    0 < stationaryDist N p q i := by
  have hdet := payoffDetDen_det_ne_zero hN hp hq
  let ν := stationaryDist N p q; let P := (transitionMatrix N p q) ^ N
  have hvec1 := stationaryDist_vecMul_transitionMatrix hdet
  have hvecN : Matrix.vecMul ν P = ν := by
    have hpow : ∀ t : ℕ, Matrix.vecMul ν ((transitionMatrix N p q) ^ t) = ν := fun t ↦ by
      induction t with
      | zero => simp [Matrix.vecMul_one]
      | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hvec1]
    exact hpow N
  obtain ⟨i₁, _, hi₁⟩ : ∃ i₁ ∈ (Finset.univ : Finset (Fin (2 ^ (2 * N)))), 0 < ν i₁ := by
    by_contra! hle; linarith [stationaryDist_sum_eq_one hdet, Finset.sum_nonpos hle]
  have hnonneg : ∀ k, 0 ≤ ν k := by
    intro i₀; by_contra! hneg
    have habs_le : ∀ j, |ν j| ≤ ∑ k, |ν k| * P k j := fun j ↦ by
      rw [(congr_fun hvecN j).symm]
      refine (Finset.abs_sum_le_sum_abs (f := fun k ↦ ν k * P k j) Finset.univ).trans
        (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
      rw [abs_mul, abs_of_pos (transitionMatrix_pow_pos hN hp hq k j)]
    have habs_lt0 : |ν 0| < ∑ k, |ν k| * P k 0 := by
      rw [(congr_fun hvecN 0).symm, abs_lt]; constructor
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
        · nlinarith [neg_abs_le (ν k), transitionMatrix_pow_pos hN hp hq k 0]
        · nlinarith [abs_of_pos hi₁, transitionMatrix_pow_pos hN hp hq i₁ 0]
      · refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_right (le_abs_self (ν k))
            (le_of_lt (transitionMatrix_pow_pos hN hp hq k 0))) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        nlinarith [abs_of_neg hneg, transitionMatrix_pow_pos hN hp hq i₀ 0]
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ habs_le j) ⟨0, Finset.mem_univ 0, habs_lt0⟩
    have hsum_eq : (∑ j, ∑ k, |ν k| * P k j) = ∑ k, |ν k| := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, sum_transitionMatrix_pow_row, mul_one]
    linarith
  change 0 < ν i; rw [(congr_fun hvecN i).symm]
  exact lt_of_lt_of_le (mul_pos hi₁ (transitionMatrix_pow_pos hN hp hq i₁ i))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hnonneg k)
      (le_of_lt (transitionMatrix_pow_pos hN hp hq k i))) (Finset.mem_univ i₁))
/-- Explicit determinant ratio formula for the expected payoff. -/
theorem expectedPayoff_eq_det_div_unconditional (N : ℕ) (p q f : Fin (2 ^ (2 * N)) → ℝ) :
    expectedPayoff N p q f = (payoffDetNum N p q f).det / (payoffDetDen N p q).det := by
  let A := payoffDetDen N p q; let last := lastState N
  calc expectedPayoff N p q f = dotProduct ((A⁻¹)ᵀ *ᵥ Pi.single last 1) f := by
        rw [expectedPayoff_def, stationaryDist_def, Matrix.transpose_nonsing_inv]
    _ = (A⁻¹ *ᵥ f) last := by rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]; simp
    _ = Ring.inverse A.det * (A.adjugate *ᵥ f) last := by
        rw [Matrix.inv_def]; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    _ = (A.det)⁻¹ * (A.updateCol last f).det := by
        rw [Ring.inverse_eq_inv', ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    _ = (payoffDetNum N p q f).det / (payoffDetDen N p q).det := by
        rw [payoffDetDen_updateCol_lastState, div_eq_mul_inv, mul_comm]
/-- Lemma 2.4 (`main.tex:287–295`): For any normalized left fixed vector `ν` of
`transitionMatrix N p q`, if `(payoffDetDen N p q).det ≠ 0` then
`dotProduct ν f = (payoffDetNum N p q f).det / (payoffDetDen N p q).det`. -/
theorem dotProduct_eq_det_div_of_stationary {N : ℕ} {p q ν : Fin (2 ^ (2 * N)) → ℝ}
    (hdet : (payoffDetDen N p q).det ≠ 0)
    (hvec : Matrix.vecMul ν (transitionMatrix N p q) = ν)
    (hsum : (∑ i, ν i) = 1) (f : Fin (2 ^ (2 * N)) → ℝ) :
    dotProduct ν f = (payoffDetNum N p q f).det / (payoffDetDen N p q).det := by
  rw [(stationaryDist_unique hdet ν).mp ⟨hvec, hsum⟩]
  exact expectedPayoff_eq_det_div_unconditional N p q f
/-- Lemma 2.4 (`main.tex:287–295`) on strictly stochastic strategies (`0 < N`): every normalized
stationary distribution `ν` satisfies
`dotProduct ν f = (payoffDetNum N p q f).det / (payoffDetDen N p q).det`. -/
theorem dotProduct_eq_det_div_of_strictlyStochastic {N : ℕ} (hN : 0 < N)
    {p q ν : Fin (2 ^ (2 * N)) → ℝ} (hp : IsStrictlyStochastic N p)
    (hq : IsStrictlyStochastic N q)
    (hvec : Matrix.vecMul ν (transitionMatrix N p q) = ν)
    (hsum : (∑ i, ν i) = 1) (f : Fin (2 ^ (2 * N)) → ℝ) :
    dotProduct ν f = (payoffDetNum N p q f).det / (payoffDetDen N p q).det :=
  dotProduct_eq_det_div_of_stationary (payoffDetDen_det_ne_zero hN hp hq) hvec hsum f

/-! #### Adaptive dynamics vector field, smoothness, and trajectories -/
/-- Adaptive dynamics vector field `\dot{\mathbf{p}}_i = \frac{\partial A(\mathbf{y}, \mathbf{p})}
{\partial y_i}\big|_{\mathbf{y} = \mathbf{p}}`. -/
noncomputable def adaptiveDynamicsField (N : ℕ) (f p : Fin (2 ^ (2 * N)) → ℝ) :
    Fin (2 ^ (2 * N)) → ℝ :=
  fun i ↦ deriv (fun x ↦ expectedPayoff N (Function.update p i x) p f) (p i)
/-- Global trajectory `\gamma : ℝ → (Fin (2 ^ (2 * N)) → ℝ)` of the adaptive dynamics ODE. -/
def IsAdaptiveTrajectory (N : ℕ) (f : Fin (2 ^ (2 * N)) → ℝ)
    (γ : ℝ → Fin (2 ^ (2 * N)) → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun τ ↦ γ τ i) (adaptiveDynamicsField N f (γ t) i) t
/-- Trajectory of the adaptive dynamics ODE on a time domain `s : Set ℝ`. -/
def IsAdaptiveTrajectoryOn (N : ℕ) (f : Fin (2 ^ (2 * N)) → ℝ) (s : Set ℝ)
    (γ : ℝ → Fin (2 ^ (2 * N)) → ℝ) : Prop :=
  ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ γ τ i) (adaptiveDynamicsField N f (γ t) i) s t
theorem adaptiveDynamicsField_def (N : ℕ) (f p : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) :
    adaptiveDynamicsField N f p i =
      deriv (fun x ↦ expectedPayoff N (Function.update p i x) p f) (p i) := by rfl
theorem isAdaptiveTrajectory_def (N : ℕ) (f : Fin (2 ^ (2 * N)) → ℝ)
    (γ : ℝ → Fin (2 ^ (2 * N)) → ℝ) : IsAdaptiveTrajectory N f γ =
      ∀ t i, HasDerivAt (fun τ ↦ γ τ i) (adaptiveDynamicsField N f (γ t) i) t := by rfl
theorem isAdaptiveTrajectoryOn_def (N : ℕ) (f : Fin (2 ^ (2 * N)) → ℝ) (s : Set ℝ)
    (γ : ℝ → Fin (2 ^ (2 * N)) → ℝ) : IsAdaptiveTrajectoryOn N f s γ = ∀ t ∈ s, ∀ i,
      HasDerivWithinAt (fun τ ↦ γ τ i) (adaptiveDynamicsField N f (γ t) i) s t := by rfl
@[simp] theorem isAdaptiveTrajectoryOn_univ_iff (N : ℕ) (f : Fin (2 ^ (2 * N)) → ℝ)
    (γ : ℝ → Fin (2 ^ (2 * N)) → ℝ) :
    IsAdaptiveTrajectoryOn N f Set.univ γ ↔ IsAdaptiveTrajectory N f γ := by
  simp [IsAdaptiveTrajectoryOn, IsAdaptiveTrajectory]
theorem IsOpen.isAdaptiveTrajectoryOn_iff {N : ℕ} {f : Fin (2 ^ (2 * N)) → ℝ}
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → Fin (2 ^ (2 * N)) → ℝ} :
    IsAdaptiveTrajectoryOn N f s γ ↔
      ∀ t ∈ s, ∀ i, HasDerivAt (fun τ ↦ γ τ i) (adaptiveDynamicsField N f (γ t) i) t :=
  forall₂_congr fun _ ht ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ h.hasDerivAt (hs.mem_nhds ht), fun h ↦ h.hasDerivWithinAt⟩
private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ j ∈ s, Differentiable ℝ (g j)) :
    Differentiable ℝ (fun x ↦ ∏ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∏ j ∈ insert a s, g j x) = fun x ↦ g a x * ∏ j ∈ s, g j x by
      ext x; exact Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
private lemma differentiable_det_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (hM : ∀ i j, Differentiable ℝ (fun x ↦ M x i j)) :
    Differentiable ℝ (fun x ↦ (M x).det) := by
  rw [show (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, M x (σ j) j by
    ext x; simp [Matrix.det_apply']]
  exact Differentiable.fun_sum fun σ _ ↦ Differentiable.const_mul
    (differentiable_finset_prod Finset.univ (fun j x ↦ M x (σ j) j) fun j _ ↦ hM (σ j) j) _
private lemma differentiable_transitionMatrix_update (N : ℕ)
    (p q : Fin (2 ^ (2 * N)) → ℝ) (i r c : Fin (2 ^ (2 * N))) :
    Differentiable ℝ (fun x ↦ transitionMatrix N (Function.update p i x) q r c) := by
  simp only [transitionMatrix_apply]
  refine Differentiable.fun_sum fun a_p _ ↦ Differentiable.fun_sum fun a_q _ ↦ ?_
  by_cases hcond : shiftAppendTwo N r a_p a_q = c
  · simp only [hcond, ↓reduceIte]; refine Differentiable.mul ?_ (differentiable_const _)
    by_cases hri : r = i
    · subst hri; cases a_p <;> simp only [Function.update_self, Action.probFactor]
      · exact differentiable_id
      · exact (differentiable_const 1).sub differentiable_id
    · simp only [Function.update_of_ne hri]; exact differentiable_const _
  · simp only [hcond, ↓reduceIte]; exact differentiable_const 0
/-- Polynomial differentiability of `(payoffDetNum N (Function.update p i x) q f).det` in `x`. -/
theorem differentiable_payoffDetNum_det_update (N : ℕ)
    (p q f : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) :
    Differentiable ℝ (fun x ↦ (payoffDetNum N (Function.update p i x) q f).det) := by
  refine differentiable_det_matrix _ fun r c ↦ ?_
  simp only [payoffDetNum, Matrix.updateCol_apply, Matrix.sub_apply]
  by_cases hc : c = lastState N
  · simp only [hc, ↓reduceIte]; exact differentiable_const _
  · simp only [hc, ↓reduceIte]
    exact (differentiable_transitionMatrix_update N p q i r c).sub (differentiable_const _)
/-- Polynomial differentiability of `(payoffDetDen N (Function.update p i x) q).det` in `x`. -/
theorem differentiable_payoffDetDen_det_update (N : ℕ)
    (p q : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) :
    Differentiable ℝ (fun x ↦ (payoffDetDen N (Function.update p i x) q).det) :=
  differentiable_payoffDetNum_det_update N p q 1 i
/-- Differentiability of `x ↦ expectedPayoff N (Function.update p i x) q f` at `x = p i` whenever
`(payoffDetDen N p q).det ≠ 0`. -/
theorem differentiableAt_expectedPayoff_update {N : ℕ} {p q : Fin (2 ^ (2 * N)) → ℝ}
    (f : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) (hdet : (payoffDetDen N p q).det ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ expectedPayoff N (Function.update p i x) q f) (p i) := by
  simp_rw [expectedPayoff_eq_det_div_unconditional]
  refine DifferentiableAt.div (differentiable_payoffDetNum_det_update N p q f i (p i))
    (differentiable_payoffDetDen_det_update N p q i (p i)) ?_
  simpa [Function.update_eq_self] using hdet
/-- Exact `HasDerivAt` characterization of `adaptiveDynamicsField N f p i` whenever
`(payoffDetDen N p p).det ≠ 0`. -/
theorem hasDerivAt_expectedPayoff_update {N : ℕ} {p : Fin (2 ^ (2 * N)) → ℝ}
    (f : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) (hdet : (payoffDetDen N p p).det ≠ 0) :
    HasDerivAt (fun x ↦ expectedPayoff N (Function.update p i x) p f)
      (adaptiveDynamicsField N f p i) (p i) :=
  (differentiableAt_expectedPayoff_update f i hdet).hasDerivAt
/-- Quotient-rule formula for `adaptiveDynamicsField N f p i` when
`(payoffDetDen N p p).det ≠ 0`. -/
theorem adaptiveDynamicsField_eq_quotient {N : ℕ} {p : Fin (2 ^ (2 * N)) → ℝ}
    (f : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) (hdet : (payoffDetDen N p p).det ≠ 0) :
    adaptiveDynamicsField N f p i =
      (deriv (fun x ↦ (payoffDetNum N (Function.update p i x) p f).det) (p i) *
          (payoffDetDen N p p).det -
        (payoffDetNum N p p f).det *
          deriv (fun x ↦ (payoffDetDen N (Function.update p i x) p).det) (p i)) /
        (payoffDetDen N p p).det ^ 2 := by
  have hnum := (differentiable_payoffDetNum_det_update N p p f i (p i)).hasDerivAt
  have hden := (differentiable_payoffDetDen_det_update N p p i (p i)).hasDerivAt
  have hdiv := hnum.div hden (by simpa [Function.update_eq_self] using hdet)
  have hfun : (fun x ↦ expectedPayoff N (Function.update p i x) p f) =
      ((fun x ↦ (payoffDetNum N (Function.update p i x) p f).det) /
        fun x ↦ (payoffDetDen N (Function.update p i x) p).det) :=
    funext fun _ ↦ expectedPayoff_eq_det_div_unconditional N _ p f
  rw [adaptiveDynamicsField_def, hfun, hdiv.deriv]; simp only [Function.update_eq_self]

end Papers.arxiv_2601_18671
