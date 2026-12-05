module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Victor Feldman, "Anomalous Partial
   Quotients in the Continued Fraction of $\sqrt{\zeta(3)-S_N}$", arXiv:2607.04077,
   https://arxiv.org/abs/2607.04077v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Monotone.Defs

import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pell Arithmetic and the Period-60 Orbit Modulo 261

This module formalizes under standard Lean axioms the arithmetic of the Pell numbers $P_k$, the
companion Pell numbers $Q_k$, the odd-index Pell subsequence $M_k = P_{2k+1}$, the Pell index
sequence $N_k = (Q_{2k+1} - 1) / 2$, and the period-$60$ modular orbit of
$r_k = (10 M_k) \bmod 261$ underlying the anomalous partial quotients of
$\sqrt{\zeta(3) - S_{N_k}}$ in `arXiv:2607.04077`.

## Main declarations

* `Papers.arxiv_2607_04077.pellP`, `Papers.arxiv_2607_04077.pellQ`: the Pell numbers $P_k$ and
  companion Pell numbers $Q_k$, together with recurrences, monotonicity, parity, and the Pell
  identity $Q_k^2 - 2 P_k^2 = (-1)^k$ (`pellQ_sq_sub_two_mul_pellP_sq`).
* `Papers.arxiv_2607_04077.pellM`, `Papers.arxiv_2607_04077.pellIndex`: the odd-index Pell
  numbers $M_k = P_{2k+1}$ and Pell index sequence $N_k = (Q_{2k+1} - 1) / 2$, satisfying
  $Q_{2k+1}^2 - 2 M_k^2 = -1$ (`pellQ_odd_sq_sub_two_mul_pellM_sq`),
  $2 N_k^2 + 2 N_k + 1 = M_k^2$ (`two_mul_pellIndex_sq_add`), two-step linear recurrences, and
  sharp growth bounds.
* `Papers.arxiv_2607_04077.pellMod`, `Papers.arxiv_2607_04077.pellEps`: the modular sequence
  $r_k = (10 M_k) \bmod 261$ and divisor correction $\epsilon_k \in \{-1, 0\}$, with minimal
  period $60$ (`pellMod_periodic`, `pellMod_minimal_period`), non-vanishing via $9 \nmid M_k$
  (`nine_not_dvd_pellM`, `pellMod_ne_zero`), sharp range $8 \le r_k \le 253$ (`eight_le_pellMod`,
  `pellMod_le_twoFiftyThree`), divisibility characterization $r_k \mid 261 \iff r_k = 29 \iff
  k \equiv 57, 62 \pmod{60}$ (`pellMod_dvd_twoSixtyOne_iff_eq_twentyNine`,
  `pellMod_dvd_twoSixtyOne_iff_modEq`), and remainder-product bounds for $r_k \nmid 261$
  (`pellMod_orbit_mul_le`, `div_pellMod_mul_mod_lt_pellM`).
* `Papers.arxiv_2607_04077.pqFiveFormula`: the closed-form fifth partial quotient expression
  $\lfloor 261 / r_k \rfloor + \epsilon_k$, its sharp range $[1, 32]$ (`pqFiveFormula_mem_Icc`),
  and its period-$60$ distribution (`card_filter_pqFiveFormula_eq_one`,
  `card_filter_oneThirtyOne_le_pellMod`).

## Source correspondence

* Section 1.1 (`\eqref{eq:pell}`, `\eqref{eq:pell-Nk}`, lines 76--96 of `q2.tex`):
  `pellP`, `pellQ`, `pellQ_sq_sub_two_mul_pellP_sq`, `pellM`, `pellQ_odd_sq_sub_two_mul_pellM_sq`,
  `pellIndex`, `two_mul_pellIndex_add_one`, `two_mul_pellIndex_sq_add`, `pellIndex_succ_int`.
* Section 1.2 (`\ref{thm:main}`, lines 108--118 of `q2.tex`) and Section 3 (Step 5 and
  `\ref{rem:rk-orbit}`, lines 344--379 of `q2.tex`): `pellMod`, `pellEps`, `pellMod_succ_modEq`,
  `pellMod_periodic`, `pellMod_minimal_period`, `nine_not_dvd_pellM`, `pellMod_ne_zero`,
  `pellMod_dvd_twoSixtyOne_iff_eq_twentyNine`, `pellMod_dvd_twoSixtyOne_iff_modEq`,
  `fiftySeven_le_of_dvd_of_three_le`, `pellMod_orbit_mul_le`, `div_pellMod_mul_mod_lt_pellM`.
* Section 6, Open Problem 2 (lines 653--657 of `q2.tex`): `pqFiveFormula`, `pqFiveFormula_mem_Icc`,
  `pqFiveFormula_six`, `card_filter_pqFiveFormula_eq_one`, `card_filter_oneThirtyOne_le_pellMod`.

## Formalization Notes

* Section 3, Step 5 (`q2.tex`, lines 363--367, `arXiv:2607.04077`): In the proof that
  $r_k = (10 M_k) \bmod 261 \neq 0$, the text equates $261 \nmid 10 M_k$ with
  "$9 \nmid M_k$ and $29 \nmid M_k$" and states that modulo $9$ (period dividing $12$) and modulo
  $29$ (period dividing $28$), $P_{2k+1} \not\equiv 0$ modulo $9$ or $29$ for any $k$. Since
  $261 = 9 \times 29$ with $\gcd(10, 261) = 1$, non-divisibility $261 \nmid 10 M_k$ is in fact
  equivalent to "$9 \nmid M_k$ or $29 \nmid M_k$": the relation $9 \nmid M_k$ holds for every $k$
  (`nine_not_dvd_pellM`) and alone suffices for $r_k \neq 0$ (`pellMod_ne_zero`), whereas
  $29 \mid M_k$ holds whenever $k \equiv 2 \pmod 5$ (`twentyNine_dvd_pellM_iff`, instantiated at
  $k = 2$ in `twentyNine_dvd_pellM_two` and at $k = 7 \ge 3$ in `twentyNine_dvd_pellM_seven`, where
  $r_k = 29 \neq 0$). In addition, for the full Pell sequence $P_n$ (rather than the odd-index
  subsequence $M_k = P_{2k+1}$), the minimal periods are $24$ modulo $9$
  (`pellP_not_periodic_twelve_mod_nine`, `pellP_periodic_twentyFour_mod_nine`), $20$ modulo $29$
  (`pellP_not_periodic_twentyEight_mod_twentyNine`, `pellP_periodic_twenty_mod_twentyNine`), and
  $120$ modulo $261$ (`pellP_not_periodic_sixty_mod_twoSixtyOne`,
  `pellP_periodic_oneTwenty_mod_twoSixtyOne`, clarifying lines 375--376 of `q2.tex`), while $M_k$
  modulo $9$, $29$, and $261$ has periods $12$, $10$, and $60$ respectively. None of these points
  affects $r_k \neq 0$, the period-$60$ orbit of $r_k$, or the main continued-fraction theorem.
-/

public section

namespace Papers.arxiv_2607_04077

/-! ### Pell and companion Pell sequences -/

/-- The Pell sequence $P_k$, defined by $P_0 = 0$, $P_1 = 1$, and
$P_{k+2} = 2 P_{k+1} + P_k$. -/
def pellP : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * pellP (k + 1) + pellP k

/-- Structural unfolding equation for `pellP`. -/
theorem pellP_def (k : ℕ) :
    pellP k = match k with | 0 => 0 | 1 => 1 | m + 2 => 2 * pellP (m + 1) + pellP m := by
  cases k with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =] theorem pellP_zero : pellP 0 = 0 := by rfl
@[simp, grind =] theorem pellP_one : pellP 1 = 1 := by rfl
@[simp, grind =] theorem pellP_add_two (k : ℕ) : pellP (k + 2) = 2 * pellP (k + 1) + pellP k := by
  rfl

/-- Evaluation $P_2 = 2$. -/
theorem pellP_two : pellP 2 = 2 := by rfl

/-- Evaluation $P_3 = 5$. -/
theorem pellP_three : pellP 3 = 5 := by rfl

/-- Evaluation $P_4 = 12$. -/
theorem pellP_four : pellP 4 = 12 := by rfl

/-- Evaluation $P_5 = 29$. -/
theorem pellP_five : pellP 5 = 29 := by rfl

/-- Evaluation $P_6 = 70$. -/
theorem pellP_six : pellP 6 = 70 := by rfl

/-- Evaluation $P_7 = 169$. -/
theorem pellP_seven : pellP 7 = 169 := by rfl

/-- Evaluation $P_8 = 408$. -/
theorem pellP_eight : pellP 8 = 408 := by rfl

/-- Evaluation $P_9 = 985$. -/
theorem pellP_nine : pellP 9 = 985 := by rfl

/-- Evaluation $P_{10} = 2378$. -/
theorem pellP_ten : pellP 10 = 2378 := by rfl

/-- Evaluation $P_{11} = 5741$. -/
theorem pellP_eleven : pellP 11 = 5741 := by rfl

private lemma pellP_succ_pos : ∀ k : ℕ, 0 < pellP (k + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by have ih := pellP_succ_pos (k + 1); rw [pellP_add_two]; omega

/-- Every Pell number of positive index is strictly positive. -/
theorem pellP_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pellP k := by
  cases k with
  | zero => omega
  | succ m => exact pellP_succ_pos m

/-- Consecutive Pell numbers are strictly increasing for all indices $k \ge 0$. -/
theorem pellP_lt_pellP_succ (k : ℕ) : pellP k < pellP (k + 1) := by
  cases k with
  | zero => decide
  | succ m => have hpos := pellP_succ_pos m; rw [pellP_add_two]; omega

/-- The Pell sequence `pellP` is strictly monotone on $\mathbb{N}$. -/
theorem pellP_strictMono : StrictMono pellP :=
  strictMono_nat_of_lt_succ pellP_lt_pellP_succ

/-- The Pell sequence `pellP` is strictly monotone on $\{k \in \mathbb{N} \mid 1 \le k\}$. -/
theorem pellP_strictMonoOn : StrictMonoOn pellP (Set.Ici 1) :=
  pellP_strictMono.strictMonoOn _

/-- The companion Pell sequence $Q_k$, defined by $Q_0 = 1$ and $Q_{k+1} = P_{k+1} + P_k$
(half of the Pell--Lucas sequence). -/
def pellQ : ℕ → ℕ
  | 0 => 1
  | k + 1 => pellP (k + 1) + pellP k

/-- Structural unfolding equation for `pellQ`. -/
theorem pellQ_def (k : ℕ) :
    pellQ k = match k with | 0 => 1 | m + 1 => pellP (m + 1) + pellP m := by
  cases k <;> rfl

@[simp, grind =] theorem pellQ_zero : pellQ 0 = 1 := by rfl
@[simp, grind =] theorem pellQ_succ (k : ℕ) : pellQ (k + 1) = pellP (k + 1) + pellP k := by rfl

/-- Evaluation $Q_1 = 1$. -/
@[grind =]
theorem pellQ_one : pellQ 1 = 1 := by rfl

/-- Two-step linear recurrence $Q_{k+2} = 2 Q_{k+1} + Q_k$ for the companion Pell numbers. -/
@[grind =]
theorem pellQ_add_two (k : ℕ) : pellQ (k + 2) = 2 * pellQ (k + 1) + pellQ k := by
  cases k with
  | zero => rfl
  | succ m => simp only [pellQ_succ, pellP_add_two]; omega

/-- Subtraction-guarded defining relation $Q_k = P_k + P_{k-1}$ for $k \ge 1$. -/
theorem pellQ_eq_add_sub {k : ℕ} (hk : 1 ≤ k) : pellQ k = pellP k + pellP (k - 1) := by
  cases k with
  | zero => omega
  | succ m => simp

/-- Evaluation $Q_2 = 3$. -/
theorem pellQ_two : pellQ 2 = 3 := by rfl

/-- Evaluation $Q_3 = 7$. -/
theorem pellQ_three : pellQ 3 = 7 := by rfl

/-- Evaluation $Q_4 = 17$. -/
theorem pellQ_four : pellQ 4 = 17 := by rfl

/-- Evaluation $Q_5 = 41$. -/
theorem pellQ_five : pellQ 5 = 41 := by rfl

/-- Evaluation $Q_6 = 99$. -/
theorem pellQ_six : pellQ 6 = 99 := by rfl

/-- Evaluation $Q_7 = 239$. -/
theorem pellQ_seven : pellQ 7 = 239 := by rfl

/-- Evaluation $Q_8 = 577$. -/
theorem pellQ_eight : pellQ 8 = 577 := by rfl

/-- Evaluation $Q_9 = 1393$. -/
theorem pellQ_nine : pellQ 9 = 1393 := by rfl

/-- Evaluation $Q_{10} = 3363$. -/
theorem pellQ_ten : pellQ 10 = 3363 := by rfl

/-- Evaluation $Q_{11} = 8119$. -/
theorem pellQ_eleven : pellQ 11 = 8119 := by rfl

/-- Every companion Pell number satisfies $1 \le Q_k$. -/
theorem one_le_pellQ (k : ℕ) : 1 ≤ pellQ k := by
  cases k with
  | zero => decide
  | succ m =>
    have hpos := pellP_succ_pos m
    rw [pellQ_succ]
    omega

/-- Every companion Pell number is strictly positive. -/
theorem pellQ_pos (k : ℕ) : 0 < pellQ k :=
  one_le_pellQ k

/-- The companion Pell sequence is strictly increasing from index $1$ onward. -/
theorem pellQ_strictMonoOn : StrictMonoOn pellQ (Set.Ici 1) := by
  intro a ha b hb hab
  have hlt : ∀ m ≥ 1, pellQ m < pellQ (m + 1) := by
    intro m hm
    cases m with
    | zero => omega
    | succ n =>
      rw [pellQ_succ (n + 1), pellQ_succ n, pellP_add_two]
      have hpos := pellP_succ_pos n
      omega
  induction hab with
  | refl => exact hlt a ha
  | step hstep ih =>
    have hm : 1 ≤ _ := le_trans ha (Nat.le_of_lt hstep)
    exact lt_trans (ih hm) (hlt _ hm)

private lemma pellQ_mod_two : ∀ k : ℕ, pellQ k % 2 = 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := pellQ_mod_two k
    have hrec := pellQ_add_two k
    omega

/-- Every companion Pell number $Q_k$ is odd. -/
theorem pellQ_odd (k : ℕ) : Odd (pellQ k) :=
  ⟨pellQ k / 2, by have h := pellQ_mod_two k; omega⟩

private lemma pellP_succ_eq_add_pellQ (k : ℕ) : pellP (k + 1) = pellP k + pellQ k := by
  cases k with
  | zero => rfl
  | succ m =>
    simp only [pellP_add_two, pellQ_succ]
    omega

private lemma pellQ_succ_eq_two_mul_pellP_add_pellQ (k : ℕ) :
    pellQ (k + 1) = 2 * pellP k + pellQ k := by
  rw [pellQ_succ, pellP_succ_eq_add_pellQ]
  omega

/-- The Pell equation identity $Q_k^2 - 2 P_k^2 = (-1)^k$ for all $k \in \mathbb{N}$. -/
theorem pellQ_sq_sub_two_mul_pellP_sq (k : ℕ) :
    (pellQ k : ℤ) ^ 2 - 2 * (pellP k : ℤ) ^ 2 = (-1 : ℤ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hp : (pellP (m + 1) : ℤ) = pellP m + pellQ m := by
      exact_mod_cast pellP_succ_eq_add_pellQ m
    have hq : (pellQ (m + 1) : ℤ) = 2 * pellP m + pellQ m := by
      exact_mod_cast pellQ_succ_eq_two_mul_pellP_add_pellQ m
    calc
      (pellQ (m + 1) : ℤ) ^ 2 - 2 * (pellP (m + 1) : ℤ) ^ 2
          = -((pellQ m : ℤ) ^ 2 - 2 * (pellP m : ℤ) ^ 2) := by
            rw [hp, hq]
            ring
      _ = (-1 : ℤ) ^ (m + 1) := by
            rw [ih, pow_succ]
            ring

/-! ### Odd-index Pell numbers $M_k$ and Pell index sequence $N_k$ -/

/-- The odd-index Pell number $M_k = P_{2k+1}$. -/
def pellM (k : ℕ) : ℕ := pellP (2 * k + 1)

/-- Defining unfolding equation for `pellM`. -/
theorem pellM_def (k : ℕ) : pellM k = pellP (2 * k + 1) := by rfl

@[simp] theorem pellM_zero : pellM 0 = 1 := by rfl
@[simp] theorem pellM_one : pellM 1 = 5 := by rfl
@[simp] theorem pellM_two : pellM 2 = 29 := by rfl
@[simp] theorem pellM_three : pellM 3 = 169 := by rfl
@[simp] theorem pellM_four : pellM 4 = 985 := by rfl
@[simp] theorem pellM_five : pellM 5 = 5741 := by rfl
@[simp] theorem pellM_six : pellM 6 = 33461 := by rfl

/-- Odd-index Pell identity $Q_{2k+1}^2 - 2 M_k^2 = -1$. -/
theorem pellQ_odd_sq_sub_two_mul_pellM_sq (k : ℕ) :
    (pellQ (2 * k + 1) : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2 = -1 := by
  rw [pellM_def, pellQ_sq_sub_two_mul_pellP_sq]
  simp [pow_add, pow_mul]

/-- Rearranged odd-index Pell identity $Q_{2k+1}^2 = 2 M_k^2 - 1$. -/
theorem pellQ_odd_sq_eq_two_mul_pellM_sq_sub_one (k : ℕ) :
    (pellQ (2 * k + 1) : ℤ) ^ 2 = 2 * (pellM k : ℤ) ^ 2 - 1 := by
  linarith [pellQ_odd_sq_sub_two_mul_pellM_sq k]

private lemma pellP_add_four_add_eq (m : ℕ) : pellP (m + 4) + pellP m = 6 * pellP (m + 2) := by
  have h1 := pellP_add_two (m + 2)
  have h2 := pellP_add_two (m + 1)
  have h3 := pellP_add_two m
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2
  omega

/-- Symmetric two-step recurrence $M_{k+2} + M_k = 6 M_{k+1}$ in $\mathbb{N}$. -/
theorem pellM_add_two_add_eq (k : ℕ) : pellM (k + 2) + pellM k = 6 * pellM (k + 1) := by
  rw [pellM_def, pellM_def, pellM_def]
  rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by omega,
    show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
  exact pellP_add_four_add_eq (2 * k + 1)

/-- Integer recurrence $M_{k+1} = 6 M_k - M_{k-1}$ for $k \ge 1$. -/
theorem pellM_succ_int {k : ℕ} (hk : 1 ≤ k) :
    (pellM (k + 1) : ℤ) = 6 * pellM k - pellM (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have hrec : (pellM (m + 2) : ℤ) + pellM m = 6 * pellM (m + 1) := by
      exact_mod_cast pellM_add_two_add_eq m
    simp only [Nat.add_sub_cancel]
    linarith

/-- The odd-index Pell sequence `pellM` is strictly monotone. -/
theorem pellM_strictMono : StrictMono pellM := by
  intro a b hab
  exact pellP_strictMono (by omega)

/-- Lower bound $1 \le M_k$ for all $k \in \mathbb{N}$. -/
theorem one_le_pellM (k : ℕ) : 1 ≤ pellM k := by
  simpa [pellM_zero] using pellM_strictMono.monotone (Nat.zero_le k)

/-- Strict positivity $0 < M_k$ for all $k \in \mathbb{N}$. -/
theorem pellM_pos (k : ℕ) : 0 < pellM k :=
  one_le_pellM k

/-- Lower bound $5 \le M_k$ for $k \ge 1$. -/
theorem five_le_pellM {k : ℕ} (hk : 1 ≤ k) : 5 ≤ pellM k := by
  simpa [pellM_one] using pellM_strictMono.monotone hk

/-- Lower bound $29 \le M_k$ for $k \ge 2$. -/
theorem twentyNine_le_pellM {k : ℕ} (hk : 2 ≤ k) : 29 ≤ pellM k := by
  simpa [pellM_two] using pellM_strictMono.monotone hk

/-- Lower bound $169 \le M_k$ for $k \ge 3$. -/
theorem oneSixtyNine_le_pellM {k : ℕ} (hk : 3 ≤ k) : 169 ≤ pellM k := by
  simpa [pellM_three] using pellM_strictMono.monotone hk

/-- Lower bound $5741 \le M_k$ for $k \ge 5$. -/
theorem fiveSevenFourOne_le_pellM {k : ℕ} (hk : 5 ≤ k) : 5741 ≤ pellM k := by
  simpa [pellM_five] using pellM_strictMono.monotone hk

/-- Geometric step bound $5 M_k < M_{k+1}$ for $k \ge 1$. -/
theorem five_mul_pellM_lt_pellM_succ {k : ℕ} (hk : 1 ≤ k) : 5 * pellM k < pellM (k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    change 5 * pellM (m + 1) < pellM (m + 2)
    have hrec := pellM_add_two_add_eq m
    have hlt : pellM m < pellM (m + 1) := pellM_strictMono (Nat.lt_succ_self m)
    omega

/-- The Pell index sequence $N_k = (Q_{2k+1} - 1) / 2$. -/
def pellIndex (k : ℕ) : ℕ := (pellQ (2 * k + 1) - 1) / 2

/-- Defining unfolding equation for `pellIndex`. -/
theorem pellIndex_def (k : ℕ) : pellIndex k = (pellQ (2 * k + 1) - 1) / 2 := by rfl

/-- Exact reconstruction $2 N_k + 1 = Q_{2k+1}$, certifying that neither truncated subtraction nor
integer division loses information in `pellIndex`. -/
theorem two_mul_pellIndex_add_one (k : ℕ) : 2 * pellIndex k + 1 = pellQ (2 * k + 1) := by
  obtain ⟨m, hm⟩ := pellQ_odd (2 * k + 1)
  rw [pellIndex_def, hm]
  omega

@[simp] theorem pellIndex_zero : pellIndex 0 = 0 := by rfl
@[simp] theorem pellIndex_one : pellIndex 1 = 3 := by rfl
@[simp] theorem pellIndex_two : pellIndex 2 = 20 := by rfl
@[simp] theorem pellIndex_three : pellIndex 3 = 119 := by rfl
@[simp] theorem pellIndex_four : pellIndex 4 = 696 := by rfl
@[simp] theorem pellIndex_five : pellIndex 5 = 4059 := by rfl
@[simp] theorem pellIndex_six : pellIndex 6 = 23660 := by rfl

/-- Quadratic Pell-index identity $2 N_k^2 + 2 N_k + 1 = M_k^2$. -/
theorem two_mul_pellIndex_sq_add (k : ℕ) :
    2 * pellIndex k ^ 2 + 2 * pellIndex k + 1 = pellM k ^ 2 := by
  have hN : (2 * pellIndex k + 1 : ℤ) = pellQ (2 * k + 1) := by
    exact_mod_cast two_mul_pellIndex_add_one k
  have hQ := pellQ_odd_sq_eq_two_mul_pellM_sq_sub_one k
  have hint : 2 * (2 * (pellIndex k : ℤ) ^ 2 + 2 * pellIndex k + 1) = 2 * (pellM k : ℤ) ^ 2 := by
    calc
      2 * (2 * (pellIndex k : ℤ) ^ 2 + 2 * pellIndex k + 1)
          = (2 * (pellIndex k : ℤ) + 1) ^ 2 + 1 := by ring
      _ = (pellQ (2 * k + 1) : ℤ) ^ 2 + 1 := by rw [hN]
      _ = 2 * (pellM k : ℤ) ^ 2 := by linarith
  have hint' : 2 * (pellIndex k : ℤ) ^ 2 + 2 * pellIndex k + 1 = (pellM k : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hint'

private lemma pellQ_add_four_add_eq (m : ℕ) : pellQ (m + 4) + pellQ m = 6 * pellQ (m + 2) := by
  have h1 := pellQ_add_two (m + 2)
  have h2 := pellQ_add_two (m + 1)
  have h3 := pellQ_add_two m
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2
  omega

/-- Symmetric two-step recurrence $N_{k+2} + N_k = 6 N_{k+1} + 2$ in $\mathbb{N}$. -/
theorem pellIndex_add_two_add_eq (k : ℕ) :
    pellIndex (k + 2) + pellIndex k = 6 * pellIndex (k + 1) + 2 := by
  have h0 := two_mul_pellIndex_add_one k
  have h1 := two_mul_pellIndex_add_one (k + 1)
  have h2 := two_mul_pellIndex_add_one (k + 2)
  have hQ := pellQ_add_four_add_eq (2 * k + 1)
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] at h1
  rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by omega] at h2
  omega

/-- Integer recurrence $N_{k+1} = 6 N_k - N_{k-1} + 2$ for $k \ge 1$. -/
theorem pellIndex_succ_int {k : ℕ} (hk : 1 ≤ k) :
    (pellIndex (k + 1) : ℤ) = 6 * pellIndex k - pellIndex (k - 1) + 2 := by
  cases k with
  | zero => omega
  | succ m =>
    have hrec : (pellIndex (m + 2) : ℤ) + pellIndex m = 6 * pellIndex (m + 1) + 2 := by
      exact_mod_cast pellIndex_add_two_add_eq m
    simp only [Nat.add_sub_cancel]
    linarith

/-- The Pell index sequence `pellIndex` is strictly monotone. -/
theorem pellIndex_strictMono : StrictMono pellIndex := by
  intro a b hab
  have hQ : pellQ (2 * a + 1) < pellQ (2 * b + 1) :=
    pellQ_strictMonoOn (by simp) (by simp) (by omega)
  have ha := two_mul_pellIndex_add_one a
  have hb := two_mul_pellIndex_add_one b
  omega

/-- Lower bound $3 \le N_k$ for $k \ge 1$. -/
theorem three_le_pellIndex {k : ℕ} (hk : 1 ≤ k) : 3 ≤ pellIndex k := by
  simpa [pellIndex_one] using pellIndex_strictMono.monotone hk

/-- Lower bound $119 \le N_k$ for $k \ge 3$. -/
theorem oneOneNine_le_pellIndex {k : ℕ} (hk : 3 ≤ k) : 119 ≤ pellIndex k := by
  simpa [pellIndex_three] using pellIndex_strictMono.monotone hk

/-! ### Fast modular state machines (internal helpers) -/

private def pellPairMod (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % m)
  | n + 1 =>
    match pellPairMod m n with
    | (a, b) => (b, (2 * b + a) % m)

private lemma pellPairMod_eq (m n : ℕ) :
    pellPairMod m n = (pellP n % m, pellP (n + 1) % m) := by
  induction n with
  | zero => simp [pellPairMod, Nat.zero_mod]
  | succ n ih =>
    rw [pellPairMod, ih, pellP_add_two]
    refine Prod.ext rfl ?_
    simp [Nat.add_mod, Nat.mul_mod]

private lemma pellP_mod_eq_fst (m n : ℕ) :
    pellP n % m = (pellPairMod m n).1 :=
  (congrArg Prod.fst (pellPairMod_eq m n)).symm

private lemma pellPairMod_add_period {m p : ℕ}
    (hp : pellPairMod m p = pellPairMod m 0) (n : ℕ) :
    pellPairMod m (n + p) = pellPairMod m n := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Nat.succ_add]
    change (match pellPairMod m (n + p) with | (a, b) => (b, (2 * b + a) % m)) =
      (match pellPairMod m n with | (a, b) => (b, (2 * b + a) % m))
    rw [ih]

private lemma pellP_mod_periodic {m p : ℕ}
    (hp : pellPairMod m p = pellPairMod m 0) (n : ℕ) :
    pellP (n + p) % m = pellP n % m := by
  rw [pellP_mod_eq_fst m (n + p), pellP_mod_eq_fst m n, pellPairMod_add_period hp n]

private lemma periodic_mod_eq {α : Type*} (f : ℕ → α) {p : ℕ}
    (hper : ∀ k, f (k + p) = f k) (k : ℕ) :
    f (k % p) = f k := by
  have hmul : ∀ q r, f (r + p * q) = f r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have hdiv := hmul (k / p) (k % p)
  have hk : k % p + p * (k / p) = k := Nat.mod_add_div k p
  rw [hk] at hdiv
  exact hdiv.symm

/-! ### Period-60 modular orbit of $r_k = (10 M_k) \bmod 261$ and $\epsilon_k$ -/

/-- The modular sequence $r_k = (10 M_k) \bmod 261$. -/
def pellMod (k : ℕ) : ℕ := (10 * pellM k) % 261

/-- Defining unfolding equation for `pellMod`. -/
theorem pellMod_def (k : ℕ) : pellMod k = (10 * pellM k) % 261 := by rfl

/-- The divisor-correction sequence $\epsilon_k$, equal to $-1$ when $r_k \mid 261$ and $0$
otherwise. -/
def pellEps (k : ℕ) : ℤ :=
  if (pellMod k : ℤ) ∣ 261 then -1 else 0

/-- Defining unfolding equation for `pellEps`. -/
theorem pellEps_def (k : ℕ) :
    pellEps k = if (pellMod k : ℤ) ∣ 261 then -1 else 0 := by rfl

/-- Value $\epsilon_k = -1$ when $r_k \mid 261$. -/
theorem pellEps_of_dvd {k : ℕ} (h : (pellMod k : ℤ) ∣ 261) : pellEps k = -1 := by
  simp [pellEps_def, h]

/-- Value $\epsilon_k = 0$ when $r_k \nmid 261$. -/
theorem pellEps_of_not_dvd {k : ℕ} (h : ¬ ((pellMod k : ℤ) ∣ 261)) : pellEps k = 0 := by
  simp [pellEps_def, h]

private def pellModAux : ℕ → ℕ × ℕ
  | 0 => (10, 50)
  | k + 1 =>
    match pellModAux k with
    | (a, b) => (b, (6 * b + 261 - a) % 261)

private lemma pellModAux_eq (k : ℕ) :
    pellModAux k = (pellMod k, pellMod (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (match pellModAux k with | (a, b) => (b, (6 * b + 261 - a) % 261)) =
      (pellMod (k + 1), pellMod (k + 2))
    rw [ih]
    refine Prod.ext rfl ?_
    have hrec := pellM_add_two_add_eq k
    simp only [pellMod_def]
    omega

private lemma pellMod_eq_aux (k : ℕ) : pellMod k = (pellModAux k).1 :=
  (congrArg Prod.fst (pellModAux_eq k)).symm

@[simp] theorem pellMod_zero : pellMod 0 = 10 := by rfl
@[simp] theorem pellMod_one : pellMod 1 = 50 := by rfl
@[simp] theorem pellMod_two : pellMod 2 = 29 := by rfl
@[simp] theorem pellMod_three : pellMod 3 = 124 := by rfl
@[simp] theorem pellMod_four : pellMod 4 = 193 := by rfl
@[simp] theorem pellMod_six : pellMod 6 = 8 := by rw [pellMod_eq_aux]; decide
@[simp] theorem pellMod_eleven : pellMod 11 = 253 := by rw [pellMod_eq_aux]; decide

/-- Euclidean decomposition $10 M_k - 261 = 261 \lfloor (10 M_k - 261) / 261 \rfloor + r_k$ in
$\mathbb{Z}$. -/
theorem ten_mul_pellM_sub_eq_ediv_add_pellMod (k : ℕ) :
    10 * (pellM k : ℤ) - 261 = 261 * ((10 * (pellM k : ℤ) - 261) / 261) + pellMod k := by
  simp only [pellMod_def]; omega

/-- Linear congruence recurrence $r_{k+1} \equiv 6 r_k - r_{k-1} \pmod{261}$ for $k \ge 1$. -/
theorem pellMod_succ_modEq {k : ℕ} (hk : 1 ≤ k) :
    (pellMod (k + 1) : ℤ) ≡ 6 * pellMod k - pellMod (k - 1) [ZMOD 261] := by
  change (pellMod (k + 1) : ℤ) % 261 = (6 * (pellMod k : ℤ) - pellMod (k - 1)) % 261
  have hrec := pellM_succ_int hk
  simp only [pellMod_def]
  omega

/-- The full Pell sequence $P_n$ modulo $9$ has period $24$. -/
theorem pellP_periodic_twentyFour_mod_nine (n : ℕ) :
    pellP (n + 24) % 9 = pellP n % 9 :=
  pellP_mod_periodic (by decide) n

/-- The full Pell sequence $P_n$ modulo $29$ has period $20$. -/
theorem pellP_periodic_twenty_mod_twentyNine (n : ℕ) :
    pellP (n + 20) % 29 = pellP n % 29 :=
  pellP_mod_periodic (by decide) n

/-- The full Pell sequence $P_n$ modulo $261 = 9 \times 29$ has period $120 = \mathrm{lcm}(24, 20)$.
-/
theorem pellP_periodic_oneTwenty_mod_twoSixtyOne (n : ℕ) :
    pellP (n + 120) % 261 = pellP n % 261 := by
  have h9a := periodic_mod_eq (fun k ↦ pellP k % 9) pellP_periodic_twentyFour_mod_nine (n + 120)
  have h9b := periodic_mod_eq (fun k ↦ pellP k % 9) pellP_periodic_twentyFour_mod_nine n
  have h29a := periodic_mod_eq (fun k ↦ pellP k % 29) pellP_periodic_twenty_mod_twentyNine (n + 120)
  have h29b := periodic_mod_eq (fun k ↦ pellP k % 29) pellP_periodic_twenty_mod_twentyNine n
  rw [show (n + 120) % 24 = n % 24 by omega] at h9a
  rw [show (n + 120) % 20 = n % 20 by omega] at h29a
  omega

/-- The odd-index Pell sequence $M_k$ modulo $261$ is periodic with period $60$. -/
theorem pellM_periodic_mod_twoSixtyOne (k : ℕ) :
    pellM (k + 60) % 261 = pellM k % 261 := by
  rw [pellM_def, pellM_def, show 2 * (k + 60) + 1 = (2 * k + 1) + 120 by omega]
  exact pellP_periodic_oneTwenty_mod_twoSixtyOne (2 * k + 1)

/-- The modular sequence $r_k = (10 M_k) \bmod 261$ is periodic with period $60$. -/
theorem pellMod_periodic (k : ℕ) : pellMod (k + 60) = pellMod k := by
  simp only [pellMod_def]
  have h := pellM_periodic_mod_twoSixtyOne k
  omega

/-- Reduction of `pellMod` modulo its period $60$. -/
theorem pellMod_mod_sixty (k : ℕ) : pellMod (k % 60) = pellMod k :=
  periodic_mod_eq pellMod pellMod_periodic k

/-- The divisor-correction sequence `pellEps` is periodic with period $60$. -/
theorem pellEps_periodic (k : ℕ) : pellEps (k + 60) = pellEps k := by
  simp only [pellEps_def, pellMod_periodic]

/-- Minimal period $60$ of `pellMod`: every positive period $p$ of $r_k$ satisfies $60 \le p$. -/
theorem pellMod_minimal_period {p : ℕ} (hp : 0 < p)
    (hper : ∀ k, pellMod (k + p) = pellMod k) : 60 ≤ p := by
  by_contra hlt
  push Not at hlt
  let i : Fin 60 := ⟨p, hlt⟩
  have hi0 : i.1 ≠ 0 := by change p ≠ 0; omega
  have hp0 : pellMod p = 10 := by simpa [pellMod_zero] using hper 0
  have hp1 : pellMod (p + 1) = 50 := by
    have h1 := hper 1
    rw [Nat.add_comm] at h1
    simpa [pellMod_one] using h1
  have hpair : pellModAux i.1 = (10, 50) := by
    change pellModAux p = (10, 50)
    rw [pellModAux_eq, hp0, hp1]
  have hcheck : ∀ j : Fin 60, j.1 ≠ 0 → pellModAux j.1 ≠ (10, 50) := by decide
  exact hcheck i hi0 hpair

/-! ### Non-vanishing modulo 9 and 261 and sharp range of $r_k$ -/

/-- The odd-index Pell sequence $M_k$ modulo $9$ has period $12$. -/
theorem pellM_periodic_mod_nine (k : ℕ) : pellM (k + 12) % 9 = pellM k % 9 := by
  rw [pellM_def, pellM_def, show 2 * (k + 12) + 1 = (2 * k + 1) + 24 by omega]
  exact pellP_periodic_twentyFour_mod_nine (2 * k + 1)

/-- No odd-index Pell number $M_k$ is divisible by $9$. -/
theorem nine_not_dvd_pellM (k : ℕ) : ¬ (9 ∣ pellM k) := by
  have hmod : pellM (k % 12) % 9 = pellM k % 9 :=
    periodic_mod_eq (fun n ↦ pellM n % 9) pellM_periodic_mod_nine k
  let i : Fin 12 := ⟨k % 12, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 12, (pellPairMod 9 (2 * j.1 + 1)).1 ≠ 0 := by decide
  have hne : pellM k % 9 ≠ 0 := by
    rw [← hmod, pellM_def, pellP_mod_eq_fst 9]
    exact hcheck i
  omega

/-- The remainder $r_k = (10 M_k) \bmod 261$ never vanishes. -/
theorem pellMod_ne_zero (k : ℕ) : pellMod k ≠ 0 := by
  intro hzero
  apply nine_not_dvd_pellM k
  rw [pellMod_def] at hzero
  omega

/-- Coarse lower bound $1 \le r_k$ for all $k \in \mathbb{N}$. -/
theorem one_le_pellMod (k : ℕ) : 1 ≤ pellMod k := by
  have hne := pellMod_ne_zero k; omega

/-- Strict positivity $0 < r_k$ for all $k \in \mathbb{N}$. -/
theorem pellMod_pos (k : ℕ) : 0 < pellMod k :=
  one_le_pellMod k

/-- Coarse upper bound $r_k \le 260$ for all $k \in \mathbb{N}$. -/
theorem pellMod_le_twoSixty (k : ℕ) : pellMod k ≤ 260 := by
  rw [pellMod_def]; omega

/-- Sharp lower bound $8 \le r_k$ across the entire period-$60$ orbit (attained at $k = 6$). -/
theorem eight_le_pellMod (k : ℕ) : 8 ≤ pellMod k := by
  let i : Fin 60 := ⟨k % 60, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 60, 8 ≤ (pellModAux j.1).1 := by decide
  rw [← pellMod_mod_sixty k, pellMod_eq_aux]
  exact hcheck i

/-- Sharp upper bound $r_k \le 253$ across the entire period-$60$ orbit (attained at $k = 11$). -/
theorem pellMod_le_twoFiftyThree (k : ℕ) : pellMod k ≤ 253 := by
  let i : Fin 60 := ⟨k % 60, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 60, (pellModAux j.1).1 ≤ 253 := by decide
  rw [← pellMod_mod_sixty k, pellMod_eq_aux]
  exact hcheck i

/-! ### Divisibility characterization of $r_k \mid 261$ -/

private lemma int_pellMod_dvd_iff_mod_eq_zero (k : ℕ) :
    ((pellMod k : ℤ) ∣ 261) ↔ 261 % pellMod k = 0 := by
  rw [show (261 : ℤ) = ((261 : ℕ) : ℤ) by rfl, Int.ofNat_dvd, Nat.dvd_iff_mod_eq_zero]

/-- The only divisor of $261$ occurring in the orbit of $r_k$ is $29$. -/
theorem pellMod_dvd_twoSixtyOne_iff_eq_twentyNine (k : ℕ) :
    (pellMod k : ℤ) ∣ 261 ↔ pellMod k = 29 := by
  rw [int_pellMod_dvd_iff_mod_eq_zero, ← pellMod_mod_sixty k, pellMod_eq_aux]
  let i : Fin 60 := ⟨k % 60, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 60, 261 % (pellModAux j.1).1 = 0 ↔ (pellModAux j.1).1 = 29 := by decide
  exact hcheck i

/-- Within each period of length $60$, the value $r_k = 29$ occurs precisely at residues $57$ and
$2$. -/
theorem pellMod_eq_twentyNine_iff_mod_sixty (k : ℕ) :
    pellMod k = 29 ↔ k % 60 = 57 ∨ k % 60 = 2 := by
  rw [← pellMod_mod_sixty k, pellMod_eq_aux]
  let i : Fin 60 := ⟨k % 60, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 60, (pellModAux j.1).1 = 29 ↔ j.1 = 57 ∨ j.1 = 2 := by decide
  exact hcheck i

@[simp]
theorem pellMod_fiftySeven : pellMod 57 = 29 :=
  (pellMod_eq_twentyNine_iff_mod_sixty 57).mpr (Or.inl rfl)

/-- Divisibility $r_k \mid 261$ holds if and only if $k \equiv 57 \pmod{60}$ or
$k \equiv 62 \pmod{60}$. -/
theorem pellMod_dvd_twoSixtyOne_iff_modEq (k : ℕ) :
    (pellMod k : ℤ) ∣ 261 ↔ k ≡ 57 [MOD 60] ∨ k ≡ 62 [MOD 60] := by
  rw [pellMod_dvd_twoSixtyOne_iff_eq_twentyNine, pellMod_eq_twentyNine_iff_mod_sixty]
  rfl

/-- Every index $k \ge 3$ with $r_k \mid 261$ satisfies $57 \le k$. -/
theorem fiftySeven_le_of_dvd_of_three_le {k : ℕ}
    (hdvd : (pellMod k : ℤ) ∣ 261) (hk : 3 ≤ k) : 57 ≤ k := by
  rw [pellMod_dvd_twoSixtyOne_iff_eq_twentyNine, pellMod_eq_twentyNine_iff_mod_sixty] at hdvd
  omega

/-- Every index $k \ge 3$ with $r_k \mid 261$ satisfies $M_{57} \le M_k$. -/
theorem pellM_fiftySeven_le_of_dvd_of_three_le {k : ℕ}
    (hdvd : (pellMod k : ℤ) ∣ 261) (hk : 3 ≤ k) : pellM 57 ≤ pellM k :=
  pellM_strictMono.monotone (fiftySeven_le_of_dvd_of_three_le hdvd hk)

/-! ### Orbit bounds for non-divisors $r_k \nmid 261$ -/

/-- When $r_k \nmid 261$, the Euclidean remainder $\rho_k = 261 \bmod r_k$ satisfies
$1 \le \rho_k$. -/
theorem one_le_twoSixtyOne_mod_pellMod {k : ℕ} (h : ¬ ((pellMod k : ℤ) ∣ 261)) :
    1 ≤ 261 % pellMod k := by
  rw [int_pellMod_dvd_iff_mod_eq_zero] at h; omega

/-- Across all indices with $r_k \nmid 261$, the product $r_k (261 \bmod r_k)$ satisfies
$15360 \le 1536 \, r_k (261 \bmod r_k)$ (equivalently $10 \le r_k (261 \bmod r_k)$, attained at
$k \equiv 0 \pmod{60}$ where $r_k = 10$ and $261 \bmod 10 = 1$). -/
theorem pellMod_orbit_mul_le {k : ℕ} (h : ¬ ((pellMod k : ℤ) ∣ 261)) :
    15360 ≤ 1536 * (pellMod k * (261 % pellMod k)) := by
  rw [int_pellMod_dvd_iff_mod_eq_zero] at h
  rw [← pellMod_mod_sixty k, pellMod_eq_aux] at h ⊢
  let i : Fin 60 := ⟨k % 60, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 60, 261 % (pellModAux j.1).1 ≠ 0 →
      15360 ≤ 1536 * ((pellModAux j.1).1 * (261 % (pellModAux j.1).1)) := by decide
  exact hcheck i h

/-- Real division bound $15360 / (r_k (261 \bmod r_k)) \le 1536$ when $r_k \nmid 261$. -/
theorem div_pellMod_mul_mod_le {k : ℕ} (h : ¬ ((pellMod k : ℤ) ∣ 261)) :
    (15360 : ℝ) / ((pellMod k : ℝ) * (261 % pellMod k : ℕ)) ≤ 1536 := by
  have hr : (0 : ℝ) < pellMod k := by exact_mod_cast pellMod_pos k
  have hrho : (0 : ℝ) < (261 % pellMod k : ℕ) := by
    exact_mod_cast one_le_twoSixtyOne_mod_pellMod h
  rw [div_le_iff₀ (mul_pos hr hrho)]
  exact_mod_cast pellMod_orbit_mul_le h

/-- For every $k \ge 3$ with $r_k \nmid 261$, $15360 < M_k \, r_k (261 \bmod r_k)$. -/
theorem lt_pellM_mul_pellMod_mul_mod {k : ℕ} (hk : 3 ≤ k) (h : ¬ ((pellMod k : ℤ) ∣ 261)) :
    15360 < pellM k * (pellMod k * (261 % pellMod k)) := by
  obtain rfl | rfl | hk5 : k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
  · simp [pellM_three, pellMod_three]
  · simp [pellM_four, pellMod_four]
  · have hM := fiveSevenFourOne_le_pellM hk5
    have horb := pellMod_orbit_mul_le h
    have hten : 10 ≤ pellMod k * (261 % pellMod k) := by omega
    calc
      15360 < 5741 * 10 := by norm_num
      _ ≤ pellM k * (pellMod k * (261 % pellMod k)) := Nat.mul_le_mul hM hten

/-- Real inequality $15360 / (r_k (261 \bmod r_k)) < M_k$ for all $k \ge 3$ with
$r_k \nmid 261$. -/
theorem div_pellMod_mul_mod_lt_pellM {k : ℕ} (hk : 3 ≤ k) (h : ¬ ((pellMod k : ℤ) ∣ 261)) :
    (15360 : ℝ) / ((pellMod k : ℝ) * (261 % pellMod k : ℕ)) < pellM k := by
  have hr : (0 : ℝ) < pellMod k := by exact_mod_cast pellMod_pos k
  have hrho : (0 : ℝ) < (261 % pellMod k : ℕ) := by
    exact_mod_cast one_le_twoSixtyOne_mod_pellMod h
  rw [div_lt_iff₀ (mul_pos hr hrho)]
  exact_mod_cast lt_pellM_mul_pellMod_mul_mod hk h

/-! ### Fifth partial quotient formula and period-60 statistics -/

/-- Closed-form expression $\lfloor 261 / r_k \rfloor + \epsilon_k$ for the fifth partial quotient
of $\sqrt{\zeta(3) - S_{N_k}}$ (valid for $k \ge 3$). -/
def pqFiveFormula (k : ℕ) : ℤ :=
  (261 : ℤ) / (pellMod k : ℤ) + pellEps k

/-- Defining unfolding equation for `pqFiveFormula`. -/
theorem pqFiveFormula_def (k : ℕ) :
    pqFiveFormula k = (261 : ℤ) / (pellMod k : ℤ) + pellEps k := by rfl

/-- Periodicity of `pqFiveFormula` with period $60$. -/
theorem pqFiveFormula_periodic (k : ℕ) : pqFiveFormula (k + 60) = pqFiveFormula k := by
  simp only [pqFiveFormula_def, pellMod_periodic, pellEps_periodic]

private def pqFiveFromMod (r : ℕ) : ℤ :=
  (261 : ℤ) / (r : ℤ) + if (r : ℤ) ∣ 261 then -1 else 0

private def pqFiveAux (k : ℕ) : ℤ :=
  pqFiveFromMod (pellModAux k).1

private lemma pqFiveFormula_eq_aux (k : ℕ) : pqFiveFormula k = pqFiveAux k := by
  simp only [pqFiveFormula_def, pellEps_def, pellMod_eq_aux, pqFiveAux, pqFiveFromMod]

/-- Over all indices $k \in \mathbb{N}$, `pqFiveFormula k` lies in the integer interval
$[1, 32]$. -/
theorem pqFiveFormula_mem_Icc (k : ℕ) :
    1 ≤ pqFiveFormula k ∧ pqFiveFormula k ≤ 32 := by
  have hmod : pqFiveFormula (k % 60) = pqFiveFormula k :=
    periodic_mod_eq pqFiveFormula pqFiveFormula_periodic k
  rw [← hmod, pqFiveFormula_eq_aux]
  let i : Fin 60 := ⟨k % 60, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 60, 1 ≤ pqFiveAux j.1 ∧ pqFiveAux j.1 ≤ 32 := by decide
  exact hcheck i

/-- Lower bound $1 \le \lfloor 261 / r_k \rfloor + \epsilon_k$. -/
theorem one_le_pqFiveFormula (k : ℕ) : 1 ≤ pqFiveFormula k :=
  (pqFiveFormula_mem_Icc k).1

/-- Sharp upper bound $\lfloor 261 / r_k \rfloor + \epsilon_k \le 32$. -/
theorem pqFiveFormula_le_thirtyTwo (k : ℕ) : pqFiveFormula k ≤ 32 :=
  (pqFiveFormula_mem_Icc k).2

/-- Whenever $r_k = 8$, the fifth partial quotient formula attains its maximum value $32$. -/
theorem pqFiveFormula_eq_thirtyTwo_of_pellMod_eq_eight {k : ℕ} (h : pellMod k = 8) :
    pqFiveFormula k = 32 := by
  rw [pqFiveFormula_def, pellEps_def, h]; decide

@[simp]
theorem pqFiveFormula_six : pqFiveFormula 6 = 32 :=
  pqFiveFormula_eq_thirtyTwo_of_pellMod_eq_eight pellMod_six

/-- Characterization of indices where `pqFiveFormula k = 1`: this holds if and only if
$131 \le r_k$. -/
theorem pqFiveFormula_eq_one_iff (k : ℕ) :
    pqFiveFormula k = 1 ↔ 131 ≤ pellMod k := by
  have hmod1 : pqFiveFormula (k % 60) = pqFiveFormula k :=
    periodic_mod_eq pqFiveFormula pqFiveFormula_periodic k
  rw [← hmod1, ← pellMod_mod_sixty k, pqFiveFormula_eq_aux, pellMod_eq_aux]
  let i : Fin 60 := ⟨k % 60, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 60, pqFiveAux j.1 = 1 ↔ 131 ≤ (pellModAux j.1).1 := by decide
  exact hcheck i

/-- Over one full period of length $60$, exactly $30$ indices satisfy `pqFiveFormula k = 1`. -/
theorem card_filter_pqFiveFormula_eq_one :
    ((Finset.range 60).filter (fun k ↦ pqFiveFormula k = 1)).card = 30 := by
  simp_rw [pqFiveFormula_eq_aux]; decide

/-- Over one full period of length $60$, exactly $30$ indices satisfy $131 \le r_k$. -/
theorem card_filter_oneThirtyOne_le_pellMod :
    ((Finset.range 60).filter (fun k ↦ 131 ≤ pellMod k)).card = 30 := by
  simp_rw [pellMod_eq_aux]; decide

/-! ### Divisibility modulo 29 and Pisano periods of the full Pell sequence -/

/-- The odd-index Pell sequence $M_k$ modulo $29$ has period $10$. -/
theorem pellM_periodic_mod_twentyNine (k : ℕ) :
    pellM (k + 10) % 29 = pellM k % 29 := by
  rw [pellM_def, pellM_def, show 2 * (k + 10) + 1 = (2 * k + 1) + 20 by omega]
  exact pellP_periodic_twenty_mod_twentyNine (2 * k + 1)

/-- At $k = 2$, $M_2 = 29$ is divisible by $29$. -/
theorem twentyNine_dvd_pellM_two : 29 ∣ pellM 2 := by simp

/-- At $k = 7 \ge 3$ (within the main theorem's regime), $M_7 = P_{15} = 195025$ is divisible by
$29$. -/
theorem twentyNine_dvd_pellM_seven : 3 ≤ 7 ∧ 29 ∣ pellM 7 := by
  refine ⟨by decide, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, pellM_def, pellP_mod_eq_fst 29 15]
  decide

/-- Exact characterization of $29 \mid M_k$: an odd-index Pell number $M_k = P_{2k+1}$ is
divisible by $29$ if and only if $k \equiv 2 \pmod 5$. -/
theorem twentyNine_dvd_pellM_iff (k : ℕ) : 29 ∣ pellM k ↔ k % 5 = 2 := by
  have hmod : pellM (k % 10) % 29 = pellM k % 29 :=
    periodic_mod_eq (fun n ↦ pellM n % 29) pellM_periodic_mod_twentyNine k
  have hk5 : (k % 10) % 5 = k % 5 := by omega
  let i : Fin 10 := ⟨k % 10, Nat.mod_lt k (by positivity)⟩
  have hcheck : ∀ j : Fin 10, (pellPairMod 29 (2 * j.1 + 1)).1 = 0 ↔ j.1 % 5 = 2 := by decide
  rw [Nat.dvd_iff_mod_eq_zero, ← hmod, ← hk5, pellM_def, pellP_mod_eq_fst 29]
  exact hcheck i

/-- The full Pell sequence $P_n$ modulo $9$ does not have period dividing $12$:
$P_{13} \equiv 8 \not\equiv 1 = P_1 \pmod 9$. -/
theorem pellP_not_periodic_twelve_mod_nine : pellP (1 + 12) % 9 ≠ pellP 1 % 9 := by
  rw [pellP_mod_eq_fst 9 13, pellP_one]; decide

/-- The full Pell sequence $P_n$ modulo $29$ does not have period dividing $28$:
$P_{28} \equiv 2 \not\equiv 0 = P_0 \pmod{29}$. -/
theorem pellP_not_periodic_twentyEight_mod_twentyNine :
    pellP (0 + 28) % 29 ≠ pellP 0 % 29 := by
  rw [pellP_mod_eq_fst 29 28, pellP_zero]; decide

/-- The full Pell sequence $P_n$ modulo $261$ does not have period $60$:
$P_{61} \equiv 233 \not\equiv 1 = P_1 \pmod{261}$ (since $P_{61} \equiv P_{13} \equiv 8 \not\equiv 1
\pmod 9$). -/
theorem pellP_not_periodic_sixty_mod_twoSixtyOne :
    pellP (1 + 60) % 261 ≠ pellP 1 % 261 := by
  intro heq
  apply pellP_not_periodic_twelve_mod_nine
  have h9 : pellP (1 + 60) % 9 = pellP (1 + 12) % 9 := by
    calc
      pellP (1 + 60) % 9 = pellP ((1 + 36) + 24) % 9 := rfl
      _ = pellP ((1 + 12) + 24) % 9 := pellP_periodic_twentyFour_mod_nine _
      _ = pellP (1 + 12) % 9 := pellP_periodic_twentyFour_mod_nine _
  omega

end Papers.arxiv_2607_04077

end
