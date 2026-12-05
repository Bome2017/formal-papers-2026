module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Digits

/-!
# Preliminaries on the `(3, 2)`-Raney Numbers, Legendre's Formula, and Base-`p` Carries

This module formalizes the foundational definitions and basic valuation and carry lemmas from
Sections 1 and 2 of Sen-Peng Eu, Zai-Ting Huang, and Louis Kao,
*Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*, `arXiv:2609.25742`.

## Main declarations

* `Papers.arxiv_2609_25742.tt`: the `(3, 2)`-Raney numbers
  `\mathcal{TT}_n = \binom{3n+1}{n} / (n+1)`, together with `tt_def`,
  `succ_dvd_three_mul_add_one_choose`, `succ_mul_tt_eq_choose`, `tt_eq_two_mul_choose_sub`,
  `three_mul_add_two_mul_tt_eq`, `three_mul_add_two_dvd_two_mul_choose`, `tt_eq_div_raney`,
  `tt_mul_factorial`, `tt_pos`, `tt_ne_zero`, and explicit values `tt_zero` through `tt_eight`.
* `Papers.arxiv_2609_25742.padicValNat_tt_add`, `Papers.arxiv_2609_25742.padicValNat_tt`,
  `Papers.arxiv_2609_25742.intCast_padicValNat_tt`: the factorial-valuation decomposition of
  `padicValNat p (tt n)` for every prime `p`.
* `Papers.arxiv_2609_25742.padicValNat_factorial_eq_sum_div_Ico`,
  `Papers.arxiv_2609_25742.padicValNat_factorial_eq_sum_div_range`,
  `Papers.arxiv_2609_25742.sub_one_mul_padicValNat_factorial`,
  `Papers.arxiv_2609_25742.padicValNat_factorial_eq_div`: Legendre's formula in floor-quotient
  and base-`p` digit-sum forms.
* `Papers.arxiv_2609_25742.normalizeCarriesAux`,
  `Papers.arxiv_2609_25742.normalizeCarries`, `Papers.arxiv_2609_25742.ElementaryCarryStep`,
  `Papers.arxiv_2609_25742.ElementaryCarrySteps`: elementary base-`p` carry normalization on
  unnormalized little-endian digit lists, order-independence via digit-sum conservation, and
  `normalizeCarries_singleton` / `elementaryCarrySteps_singleton_eq_padicValNat`.
* `Papers.arxiv_2609_25742.linPreDigits`, `Papers.arxiv_2609_25742.linearCarryCount`: the
  digitwise carry count `c_p(a * n + b)` with `sub_one_mul_linearCarryCount_add_sum_digits`,
  `padicValNat_factorial_linear`, `linearCarryCount_base_mul_add`, and
  `linearCarryCount_one_one`.
* `Papers.arxiv_2609_25742.padicValNat_tt_add_carry`,
  `Papers.arxiv_2609_25742.padicValNat_tt_eq_carry`,
  `Papers.arxiv_2609_25742.intCast_padicValNat_tt_eq_carry`,
  `Papers.arxiv_2609_25742.sub_one_mul_padicValNat_tt_add_sum_digits`,
  `Papers.arxiv_2609_25742.not_dvd_tt_iff_carry`,
  `Papers.arxiv_2609_25742.not_dvd_tt_iff_sum_digits`: the carry and digit-sum formulas for
  `padicValNat p (tt n)` and prime non-divisibility criteria.

## Source correspondence

* Section 1 (`\label{sec:intro}`): `tt`, `tt_eq_div_raney`, `tt_zero`–`tt_eight`.
* Equation (2.1) (`\label{vp}`): `padicValNat_tt_add`, `padicValNat_tt`,
  `intCast_padicValNat_tt`.
* Lemma 2.1 (`\label{lem:Legendre}`): `padicValNat_factorial_eq_sum_div_Ico`,
  `padicValNat_factorial_eq_sum_div_range`, `sub_one_mul_padicValNat_factorial`,
  `padicValNat_factorial_eq_div`.
* Lemma 2.2 (`\label{lem:carry}`): `normalizeCarries`, `ElementaryCarryStep`,
  `ElementaryCarrySteps`, `normalizeCarries_singleton`, `normalizeCarries_cons_replicate_zero`,
  `elementaryCarrySteps_singleton_eq_padicValNat`.
* Lemma 2.3 (`\label{lem:anb}`): `linPreDigits`, `linearCarryCount`,
  `sub_one_mul_linearCarryCount_add_sum_digits`, `padicValNat_factorial_linear`.
* Proposition 2.4 (`\label{prop:carryTT}`): `padicValNat_tt_add_carry`,
  `padicValNat_tt_eq_carry`, `intCast_padicValNat_tt_eq_carry`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat

/-! ### The `(3, 2)`-Raney Numbers `\mathcal{TT}_n` -/

/-- The `n`-th `(3, 2)`-Raney number `\mathcal{TT}_n = \binom{3n+1}{n} / (n+1)`. -/
def tt (n : ℕ) : ℕ :=
  (3 * n + 1).choose n / (n + 1)

/-- Definitional expansion of `tt`. -/
theorem tt_def (n : ℕ) : tt n = (3 * n + 1).choose n / (n + 1) :=
  rfl

private lemma succ_mul_choose_sub_eq (n : ℕ) :
    (2 * (3 * n + 1).choose n - (3 * n + 1).choose (n + 1)) * (n + 1) =
      (3 * n + 1).choose n := by
  have hrec : (3 * n + 1).choose (n + 1) * (n + 1) = (3 * n + 1).choose n * (2 * n + 1) := by
    simpa [show 3 * n + 1 - n = 2 * n + 1 by omega] using
      Nat.choose_succ_right_eq (3 * n + 1) n
  have hle : (3 * n + 1).choose (n + 1) ≤ 2 * (3 * n + 1).choose n := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
    rw [hrec]
    calc
      (3 * n + 1).choose n * (2 * n + 1)
        ≤ (3 * n + 1).choose n * (2 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (3 * n + 1).choose n * (n + 1) := by ring
  rw [Nat.mul_sub_right_distrib, hrec]
  have hsub : (3 * n + 1).choose n * (2 * n + 1) ≤ 2 * (3 * n + 1).choose n * (n + 1) := by
    rw [← hrec]
    exact Nat.mul_le_mul_right _ hle
  zify [hle, hsub]
  ring

/-- `n + 1` always divides `\binom{3n+1}{n}`. -/
theorem succ_dvd_three_mul_add_one_choose (n : ℕ) : n + 1 ∣ (3 * n + 1).choose n :=
  ⟨2 * (3 * n + 1).choose n - (3 * n + 1).choose (n + 1),
    by rw [Nat.mul_comm (n + 1), succ_mul_choose_sub_eq]⟩

/-- Fundamental multiplication identity `(n + 1) * tt n = \binom{3n+1}{n}`. -/
theorem succ_mul_tt_eq_choose (n : ℕ) : (n + 1) * tt n = (3 * n + 1).choose n := by
  rw [tt_def]
  exact Nat.mul_div_cancel' (succ_dvd_three_mul_add_one_choose n)

/-- Difference expression `tt n = 2 * \binom{3n+1}{n} - \binom{3n+1}{n+1}`. -/
theorem tt_eq_two_mul_choose_sub (n : ℕ) :
    tt n = 2 * (3 * n + 1).choose n - (3 * n + 1).choose (n + 1) := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) ?_
  rw [Nat.mul_comm (tt n), succ_mul_tt_eq_choose, succ_mul_choose_sub_eq]

/-- Raney multiplication identity `(3n + 2) * tt n = 2 * \binom{3n+2}{n}`. -/
theorem three_mul_add_two_mul_tt_eq (n : ℕ) :
    (3 * n + 2) * tt n = 2 * (3 * n + 2).choose n := by
  have h := Nat.choose_mul_succ_eq (3 * n + 1) n
  rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega,
    show 3 * n + 2 - n = 2 * (n + 1) by omega, ← succ_mul_tt_eq_choose n] at h
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) ?_
  calc
    (n + 1) * ((3 * n + 2) * tt n) = (n + 1) * tt n * (3 * n + 2) := by ring
    _ = (3 * n + 2).choose n * (2 * (n + 1)) := h
    _ = (n + 1) * (2 * (3 * n + 2).choose n) := by ring

/-- `3n + 2` divides `2 * \binom{3n+2}{n}`. -/
theorem three_mul_add_two_dvd_two_mul_choose (n : ℕ) :
    3 * n + 2 ∣ 2 * (3 * n + 2).choose n :=
  ⟨tt n, (three_mul_add_two_mul_tt_eq n).symm⟩

/-- Raney quotient form `tt n = 2 * \binom{3n+2}{n} / (3n + 2)`. -/
theorem tt_eq_div_raney (n : ℕ) : tt n = 2 * (3 * n + 2).choose n / (3 * n + 2) := by
  rw [← three_mul_add_two_mul_tt_eq n, Nat.mul_div_cancel_left _ (by omega)]

/-- Exact factorial identity `tt n * (n + 1)! * (2 * n + 1)! = (3 * n + 1)!`. -/
theorem tt_mul_factorial (n : ℕ) :
    tt n * (n + 1)! * (2 * n + 1)! = (3 * n + 1)! := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 1 by omega)
  rw [show 3 * n + 1 - n = 2 * n + 1 by omega, ← succ_mul_tt_eq_choose n] at h
  calc
    tt n * (n + 1)! * (2 * n + 1)!
      = tt n * ((n + 1) * n !) * (2 * n + 1)! := by rw [Nat.factorial_succ]
    _ = (n + 1) * tt n * n ! * (2 * n + 1)! := by ring
    _ = (3 * n + 1)! := h

/-- Every `(3, 2)`-Raney number is positive. -/
theorem tt_pos (n : ℕ) : 0 < tt n := by
  have hpos : 0 < (n + 1) * tt n := by
    rw [succ_mul_tt_eq_choose]
    exact Nat.choose_pos (by omega)
  exact Nat.pos_of_mul_pos_left hpos

/-- Every `(3, 2)`-Raney number is nonzero. -/
theorem tt_ne_zero (n : ℕ) : tt n ≠ 0 :=
  (tt_pos n).ne'

private lemma tt_eq_of_mul_factorial {n v : ℕ}
    (h : v * (n + 1)! * (2 * n + 1)! = (3 * n + 1)!) : tt n = v := by
  rw [← tt_mul_factorial n, Nat.mul_assoc, Nat.mul_assoc] at h
  exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    h).symm

/-- Base evaluation `tt 0 = 1`. -/
@[simp] theorem tt_zero : tt 0 = 1 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 1 = 2`. -/
@[simp] theorem tt_one : tt 1 = 2 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 2 = 7`. -/
@[simp] theorem tt_two : tt 2 = 7 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 3 = 30`. -/
@[simp] theorem tt_three : tt 3 = 30 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 4 = 143`. -/
@[simp] theorem tt_four : tt 4 = 143 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 5 = 728`. -/
@[simp] theorem tt_five : tt 5 = 728 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 6 = 3876`. -/
@[simp] theorem tt_six : tt 6 = 3876 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 7 = 21318`. -/
@[simp]
theorem tt_seven : tt 7 = 21318 := tt_eq_of_mul_factorial (by decide)
/-- Base evaluation `tt 8 = 120175`. -/
@[simp]
theorem tt_eight : tt 8 = 120175 := tt_eq_of_mul_factorial (by decide)

/-! ### Factorial Valuation Decomposition and Legendre's Formula -/

/-- Additive `p`-adic valuation identity for `tt n`. -/
theorem padicValNat_tt_add {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (tt n) + padicValNat p (2 * n + 1)! + padicValNat p (n + 1)! =
      padicValNat p (3 * n + 1)! := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hmul := congrArg (padicValNat p) (tt_mul_factorial n)
  simp only [Nat.padicValNat_def] at hmul ⊢
  rw [Nat.multiplicity_mul (Nat.mul_ne_zero (tt_ne_zero n) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.multiplicity_mul (tt_ne_zero n) (Nat.factorial_ne_zero _)] at hmul
  omega

/-- Subtractive `p`-adic valuation formula for `tt n`. -/
theorem padicValNat_tt {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (tt n) =
      padicValNat p (3 * n + 1)! - padicValNat p (2 * n + 1)! - padicValNat p (n + 1)! := by
  have h := padicValNat_tt_add hp n
  omega

/-- Integer-cast `p`-adic valuation formula for `tt n`. -/
theorem intCast_padicValNat_tt {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p (tt n) : ℤ) =
      (padicValNat p (3 * n + 1)! : ℤ) - padicValNat p (2 * n + 1)! - padicValNat p (n + 1)! := by
  have h := padicValNat_tt_add hp n
  omega

/-- Legendre's formula over `Finset.Ico 1 b` for any upper bound `b > Nat.log p n`. -/
theorem padicValNat_factorial_eq_sum_div_Ico {p : ℕ} (hp : p.Prime) {n b : ℕ}
    (hnb : Nat.log p n < b) :
    padicValNat p n ! = ∑ j ∈ Finset.Ico 1 b, n / p ^ j := by
  have hfp : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, _root_.multiplicity_factorial hnb]

/-- Legendre's formula indexed by `Finset.range h` for any `h ≥ Nat.log p n`. -/
theorem padicValNat_factorial_eq_sum_div_range {p : ℕ} (hp : p.Prime) {n h : ℕ}
    (hnh : Nat.log p n ≤ h) :
    padicValNat p n ! = ∑ j ∈ Finset.range h, n / p ^ (j + 1) := by
  rw [padicValNat_factorial_eq_sum_div_Ico hp (Nat.lt_succ_of_le hnh),
    ← Ico_zero_eq_range, Finset.sum_Ico_add' (fun j ↦ n / p ^ j) 0 h 1]

/-- Legendre's digit-sum identity `(p - 1) * padicValNat p n ! = n - (Nat.digits p n).sum`. -/
theorem sub_one_mul_padicValNat_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n ! = n - (Nat.digits p n).sum := by
  rw [Nat.padicValNat_def, hp.sub_one_mul_multiplicity_factorial]

/-- Closed-form digit-sum formula for `padicValNat p n !`. -/
theorem padicValNat_factorial_eq_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n ! = (n - (Nat.digits p n).sum) / (p - 1) := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← sub_one_mul_padicValNat_factorial hp n, Nat.mul_div_cancel_left _ hpos]

/-! ### Elementary Base-`p` Carries and Factorial Normalization -/

/-- Auxiliary carry-count accumulator normalizing a little-endian list `L` of arbitrary nonnegative
digits in base `p` with incoming carry `carry` (`0` when `p < 2`). -/
def normalizeCarriesAux (p : ℕ) : List ℕ → ℕ → ℕ
  | [], carry =>
    if hp : 2 ≤ p then
      if hc : carry = 0 then 0
      else
        have : carry / p < carry := Nat.div_lt_self (Nat.pos_of_ne_zero hc) hp
        carry / p + normalizeCarriesAux p [] (carry / p)
    else 0
  | d :: ds, carry =>
    if 2 ≤ p then
      (d + carry) / p + normalizeCarriesAux p ds ((d + carry) / p)
    else 0
termination_by L carry => (L.length, carry)

/-- Definitional case-expansion of `normalizeCarriesAux`. -/
theorem normalizeCarriesAux_def (p : ℕ) (L : List ℕ) (carry : ℕ) :
    normalizeCarriesAux p L carry =
      match L with
      | [] =>
        if 2 ≤ p then
          if carry = 0 then 0 else carry / p + normalizeCarriesAux p [] (carry / p)
        else 0
      | d :: ds =>
        if 2 ≤ p then
          (d + carry) / p + normalizeCarriesAux p ds ((d + carry) / p)
        else 0 := by
  cases L with
  | nil =>
    conv_lhs => rw [normalizeCarriesAux]; dsimp only
    by_cases hp : 2 ≤ p <;> [ (by_cases hc : carry = 0 <;> simp [hp, hc]); simp [hp] ]
  | cons d ds => conv_lhs => rw [normalizeCarriesAux]

/-- Total number of elementary carries needed to normalize an unnormalized little-endian base-`p`
digit list `L` (`0` when `p < 2`). -/
def normalizeCarries (p : ℕ) (L : List ℕ) : ℕ :=
  normalizeCarriesAux p L 0

/-- Definitional expansion of `normalizeCarries`. -/
theorem normalizeCarries_def (p : ℕ) (L : List ℕ) :
    normalizeCarries p L = normalizeCarriesAux p L 0 :=
  rfl

/-- `normalizeCarriesAux` vanishes for degenerate bases `p < 2`. -/
@[simp]
theorem normalizeCarriesAux_of_lt_two {p : ℕ} (hp : p < 2) (L : List ℕ) (carry : ℕ) :
    normalizeCarriesAux p L carry = 0 := by
  cases L with
  | nil => simp [normalizeCarriesAux, Nat.not_le.mpr hp]
  | cons d ds => simp [normalizeCarriesAux, Nat.not_le.mpr hp]

/-- `normalizeCarries` vanishes for degenerate bases `p < 2`. -/
@[simp]
theorem normalizeCarries_of_lt_two {p : ℕ} (hp : p < 2) (L : List ℕ) :
    normalizeCarries p L = 0 :=
  normalizeCarriesAux_of_lt_two hp L 0

/-- Normalizing an empty digit list with zero incoming carry produces zero carries. -/
@[simp]
theorem normalizeCarriesAux_nil_zero (p : ℕ) :
    normalizeCarriesAux p [] 0 = 0 := by
  simp [normalizeCarriesAux]

/-- Normalizing the empty digit list produces zero carries. -/
@[simp]
theorem normalizeCarries_nil (p : ℕ) : normalizeCarries p [] = 0 :=
  normalizeCarriesAux_nil_zero p

/-- Recursive step of `normalizeCarriesAux` on an empty digit list with positive incoming carry. -/
theorem normalizeCarriesAux_nil_of_pos {p : ℕ} (hp : 2 ≤ p) {carry : ℕ} (hc : 0 < carry) :
    normalizeCarriesAux p [] carry = carry / p + normalizeCarriesAux p [] (carry / p) := by
  conv_lhs => rw [normalizeCarriesAux]
  simp [hp, hc.ne']

/-- Recursive step of `normalizeCarriesAux` on a nonempty digit list for `2 ≤ p`. -/
theorem normalizeCarriesAux_cons {p : ℕ} (hp : 2 ≤ p) (d : ℕ) (ds : List ℕ) (carry : ℕ) :
    normalizeCarriesAux p (d :: ds) carry =
      (d + carry) / p + normalizeCarriesAux p ds ((d + carry) / p) := by
  conv_lhs => rw [normalizeCarriesAux]
  simp [hp]

/-- Recursive step of `normalizeCarries` on a nonempty digit list for `2 ≤ p`. -/
theorem normalizeCarries_cons {p : ℕ} (hp : 2 ≤ p) (d : ℕ) (ds : List ℕ) :
    normalizeCarries p (d :: ds) = d / p + normalizeCarriesAux p ds (d / p) := by
  simpa [normalizeCarries_def] using normalizeCarriesAux_cons hp d ds 0

/-- An empty digit list with incoming carry `carry < p` produces zero carries. -/
theorem normalizeCarriesAux_nil_eq_zero_of_lt {p carry : ℕ} (hc : carry < p) :
    normalizeCarriesAux p [] carry = 0 := by
  by_cases hp : 2 ≤ p
  · rcases Nat.eq_zero_or_pos carry with rfl | hpos
    · simp
    · rw [normalizeCarriesAux_nil_of_pos hp hpos, Nat.div_eq_of_lt hc,
        normalizeCarriesAux_nil_zero]
  · exact normalizeCarriesAux_of_lt_two (Nat.lt_of_not_ge hp) [] carry

/-- Any proper base-`p` digit list (all entries `< p`) requires zero carries to normalize. -/
theorem normalizeCarries_eq_zero_of_lt (p : ℕ) {L : List ℕ} (hL : ∀ d ∈ L, d < p) :
    normalizeCarries p L = 0 := by
  by_cases hp : 2 ≤ p
  · induction L with
    | nil => simp
    | cons d ds ih =>
      have hd : d < p := hL d List.mem_cons_self
      have hds : ∀ x ∈ ds, x < p := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
      rw [normalizeCarries_cons hp, Nat.div_eq_of_lt hd, Nat.zero_add]
      exact ih hds
  · exact normalizeCarries_of_lt_two (Nat.lt_of_not_ge hp) L

/-- Proper canonical digits `Nat.digits p n` require zero carries to normalize. -/
@[simp]
theorem normalizeCarries_digits (p n : ℕ) : normalizeCarries p (Nat.digits p n) = 0 := by
  by_cases hp : 2 ≤ p
  · exact normalizeCarries_eq_zero_of_lt p fun _ hd ↦ Nat.digits_lt_base hp hd
  · exact normalizeCarries_of_lt_two (Nat.lt_of_not_ge hp) _

/-- Appending a trailing zero digit does not change `normalizeCarriesAux`. -/
theorem normalizeCarriesAux_append_zero (p : ℕ) (L : List ℕ) (carry : ℕ) :
    normalizeCarriesAux p (L ++ [0]) carry = normalizeCarriesAux p L carry := by
  by_cases hp : 2 ≤ p
  · induction L generalizing carry with
    | nil =>
      rw [List.nil_append, normalizeCarriesAux_cons hp, Nat.zero_add]
      rcases eq_or_ne carry 0 with rfl | hc
      · simp
      · rw [normalizeCarriesAux_nil_of_pos hp (Nat.pos_of_ne_zero hc)]
    | cons d ds ih =>
      rw [List.cons_append, normalizeCarriesAux_cons hp, normalizeCarriesAux_cons hp, ih]
  · simp [Nat.lt_of_not_ge hp]

/-- Appending any number of trailing zero digits does not change `normalizeCarries`. -/
@[simp]
theorem normalizeCarries_append_replicate_zero (p k : ℕ) (L : List ℕ) :
    normalizeCarries p (L ++ List.replicate k 0) = normalizeCarries p L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, normalizeCarries_def,
      normalizeCarriesAux_append_zero, ← normalizeCarries_def, ih]

private theorem sum_digits_ofDigits_eq_sum_of_lt {p : ℕ} (hp : 2 ≤ p) :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < p) → (Nat.digits p (Nat.ofDigits p L)).sum = L.sum
  | [], _ => by simp
  | d :: ds, hL => by
    have hd : d < p := hL d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < p := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rw [Nat.ofDigits_cons, Nat.sum_digits_add_mul hd, List.sum_cons,
      sum_digits_ofDigits_eq_sum_of_lt hp hds]

/-- Digit-sum conservation law for `normalizeCarriesAux` in base `p ≥ 2`. -/
theorem sub_one_mul_normalizeCarriesAux_add_sum_digits {p : ℕ} (hp : 2 ≤ p) :
    ∀ (L : List ℕ) (carry : ℕ),
      (p - 1) * normalizeCarriesAux p L carry + (Nat.digits p (Nat.ofDigits p L + carry)).sum =
        L.sum + carry
  | [], carry => by
    induction carry using Nat.strong_induction_on with
    | ind carry ih =>
      rcases eq_or_ne carry 0 with rfl | hc
      · simp
      · have hcpos : 0 < carry := Nat.pos_of_ne_zero hc
        have hlt : carry / p < carry := Nat.div_lt_self hcpos hp
        have hih := ih (carry / p) hlt
        have hdiv : carry % p + p * (carry / p) = carry := Nat.mod_add_div carry p
        have hmod : carry % p < p := Nat.mod_lt carry (by omega)
        have hdig : (Nat.digits p carry).sum = carry % p + (Nat.digits p (carry / p)).sum := by
          conv_lhs => rw [← hdiv]
          exact Nat.sum_digits_add_mul hmod (carry / p)
        rw [Nat.ofDigits_nil, Nat.zero_add, List.sum_nil, Nat.zero_add,
          normalizeCarriesAux_nil_of_pos hp hcpos, Nat.mul_add, hdig]
        simp only [Nat.ofDigits_nil, Nat.zero_add, List.sum_nil] at hih
        have hp1 : 1 ≤ p := by omega
        zify [hp1] at hdiv hih ⊢
        linarith
  | d :: ds, carry => by
    set q := (d + carry) / p
    set r := (d + carry) % p
    have hih := sub_one_mul_normalizeCarriesAux_add_sum_digits hp ds q
    have hr : r < p := Nat.mod_lt _ (by omega)
    have hdiv : r + p * q = d + carry := Nat.mod_add_div (d + carry) p
    have hof : Nat.ofDigits p (d :: ds) + carry = r + p * (Nat.ofDigits p ds + q) := by
      rw [Nat.ofDigits_cons]
      linarith
    have hdig :
        (Nat.digits p (Nat.ofDigits p (d :: ds) + carry)).sum =
          r + (Nat.digits p (Nat.ofDigits p ds + q)).sum := by
      rw [hof, Nat.sum_digits_add_mul hr]
    rw [normalizeCarriesAux_cons hp, show (d + carry) / p = q by rfl, Nat.mul_add, hdig,
      List.sum_cons]
    have hp1 : 1 ≤ p := by omega
    zify [hp1] at hdiv hih ⊢
    linarith

/-- Universal digit-sum conservation law for `normalizeCarries` in base `p ≥ 2`:
`(p - 1) * normalizeCarries p L + (Nat.digits p (Nat.ofDigits p L)).sum = L.sum`. -/
theorem sub_one_mul_normalizeCarries_add_sum_digits {p : ℕ} (hp : 2 ≤ p) (L : List ℕ) :
    (p - 1) * normalizeCarries p L + (Nat.digits p (Nat.ofDigits p L)).sum = L.sum := by
  simpa [normalizeCarries_def] using sub_one_mul_normalizeCarriesAux_add_sum_digits hp L 0

/-- Normalizing a digit list can only decrease its base-`p` digit sum. -/
theorem sum_digits_ofDigits_le {p : ℕ} (hp : 2 ≤ p) (L : List ℕ) :
    (Nat.digits p (Nat.ofDigits p L)).sum ≤ L.sum := by
  have h := sub_one_mul_normalizeCarries_add_sum_digits hp L
  omega

/-- Normalizing the singleton list `[n]` in prime base `p` requires `padicValNat p n !` carries. -/
theorem normalizeCarries_singleton {p : ℕ} (hp : p.Prime) (n : ℕ) :
    normalizeCarries p [n] = padicValNat p n ! := by
  have h1 := sub_one_mul_normalizeCarries_add_sum_digits hp.two_le [n]
  have h2 := sub_one_mul_padicValNat_factorial hp n
  have hle : (Nat.digits p n).sum ≤ n := Nat.digit_sum_le p n
  simp only [Nat.ofDigits_singleton, List.sum_cons, List.sum_nil, Nat.add_zero] at h1
  have hmul : (p - 1) * normalizeCarries p [n] = (p - 1) * padicValNat p n ! := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hmul

/-- Normalizing `(0 ⋯ 0 n)_p` with any number of leading zeros in prime base `p` requires
`padicValNat p n !` carries. -/
theorem normalizeCarries_cons_replicate_zero {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    normalizeCarries p (n :: List.replicate k 0) = padicValNat p n ! := by
  rw [show n :: List.replicate k 0 = [n] ++ List.replicate k 0 from rfl,
    normalizeCarries_append_replicate_zero, normalizeCarries_singleton hp n]

/-- One elementary base-`p` carry step: subtracting `p` from a digit `d ≥ p` and adding `1` to
the next digit (creating a new high-order digit `1` when at the end of the list). -/
inductive ElementaryCarryStep (p : ℕ) : List ℕ → List ℕ → Prop
  | headNil {d : ℕ} (hd : p ≤ d) : ElementaryCarryStep p [d] [d - p, 1]
  | headCons {d e : ℕ} {es : List ℕ} (hd : p ≤ d) :
      ElementaryCarryStep p (d :: e :: es) ((d - p) :: (e + 1) :: es)
  | tail {d : ℕ} {ds ds' : List ℕ} (h : ElementaryCarryStep p ds ds') :
      ElementaryCarryStep p (d :: ds) (d :: ds')

/-- A sequence of `k` elementary base-`p` carry steps transforming `L` into `L'`. -/
inductive ElementaryCarrySteps (p : ℕ) : ℕ → List ℕ → List ℕ → Prop
  | refl (L : List ℕ) : ElementaryCarrySteps p 0 L L
  | step {k : ℕ} {L L₁ L₂ : List ℕ} (h₁ : ElementaryCarryStep p L L₁)
      (hrest : ElementaryCarrySteps p k L₁ L₂) :
      ElementaryCarrySteps p (k + 1) L L₂

/-- An elementary carry step preserves the represented natural number `Nat.ofDigits p`. -/
theorem ElementaryCarryStep.ofDigits_eq {p : ℕ} {L L' : List ℕ}
    (h : ElementaryCarryStep p L L') : Nat.ofDigits p L' = Nat.ofDigits p L := by
  induction h with
  | headNil hd =>
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    omega
  | headCons hd =>
    simp only [Nat.ofDigits_cons]
    zify [hd]
    ring
  | tail _ ih =>
    simp only [Nat.ofDigits_cons, ih]

/-- An elementary carry step decreases the digit sum by `p - 1` whenever `1 ≤ p`. -/
theorem ElementaryCarryStep.sum_add {p : ℕ} (hp : 1 ≤ p) {L L' : List ℕ}
    (h : ElementaryCarryStep p L L') : L'.sum + (p - 1) = L.sum := by
  induction h with
  | headNil hd =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  | headCons hd =>
    simp only [List.sum_cons]
    omega
  | tail _ ih =>
    simp only [List.sum_cons]
    omega

/-- Any chain of elementary carry steps preserves `Nat.ofDigits p`. -/
theorem ElementaryCarrySteps.ofDigits_eq {p k : ℕ} {L L' : List ℕ}
    (h : ElementaryCarrySteps p k L L') : Nat.ofDigits p L' = Nat.ofDigits p L := by
  induction h with
  | refl _ => rfl
  | step h₁ _ ih => exact ih.trans h₁.ofDigits_eq

/-- A chain of `k` elementary carry steps decreases the digit sum by `(p - 1) * k`. -/
theorem ElementaryCarrySteps.sum_add {p k : ℕ} (hp : 1 ≤ p) {L L' : List ℕ}
    (h : ElementaryCarrySteps p k L L') : L'.sum + (p - 1) * k = L.sum := by
  induction h with
  | refl _ => simp
  | step h₁ _ ih =>
    have hs := h₁.sum_add hp
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Any sequence of elementary base-`p` carries normalizing `L` to proper base-`p` digits takes
exactly `normalizeCarries p L` steps, independently of carry order. -/
theorem ElementaryCarrySteps.length_eq_normalizeCarries {p k : ℕ} (hp : 2 ≤ p) {L L' : List ℕ}
    (h : ElementaryCarrySteps p k L L') (hnorm : ∀ d ∈ L', d < p) :
    k = normalizeCarries p L := by
  have hcons := sub_one_mul_normalizeCarries_add_sum_digits hp L
  have hsum := h.sum_add (by omega)
  have hdig : (Nat.digits p (Nat.ofDigits p L)).sum = L'.sum := by
    rw [← h.ofDigits_eq]
    exact sum_digits_ofDigits_eq_sum_of_lt hp hnorm
  have hmul : (p - 1) * k = (p - 1) * normalizeCarries p L := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp) hmul

private lemma exists_elementaryCarryStep_of_exists_le {p : ℕ} :
    ∀ {L : List ℕ}, (∃ d ∈ L, p ≤ d) → ∃ L₁, ElementaryCarryStep p L L₁
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | d :: ds, ⟨x, hmem, hx⟩ => by
    by_cases hd : p ≤ d
    · cases ds with
      | nil => exact ⟨[d - p, 1], ElementaryCarryStep.headNil hd⟩
      | cons e es => exact ⟨(d - p) :: (e + 1) :: es, ElementaryCarryStep.headCons hd⟩
    · rcases List.mem_cons.mp hmem with rfl | hds
      · exact absurd hx hd
      · obtain ⟨ds', hds'⟩ := exists_elementaryCarryStep_of_exists_le ⟨x, hds, hx⟩
        exact ⟨d :: ds', ElementaryCarryStep.tail hds'⟩

/-- Every digit list `L` can be normalized to proper base-`p` digits (`< p`) in
`normalizeCarries p L` elementary carry steps when `2 ≤ p`. -/
theorem exists_elementaryCarrySteps_normalized {p : ℕ} (hp : 2 ≤ p) (L : List ℕ) :
    ∃ L', (∀ d ∈ L', d < p) ∧ ElementaryCarrySteps p (normalizeCarries p L) L L' := by
  suffices h : ∀ s : ℕ, ∀ M : List ℕ, M.sum = s →
      ∃ k L', (∀ d ∈ L', d < p) ∧ ElementaryCarrySteps p k M L' by
    obtain ⟨k, L', hnorm, hsteps⟩ := h L.sum L rfl
    have hk := hsteps.length_eq_normalizeCarries hp hnorm
    exact ⟨L', hnorm, hk ▸ hsteps⟩
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro M hM
    by_cases hnorm : ∀ d ∈ M, d < p
    · exact ⟨0, M, hnorm, ElementaryCarrySteps.refl M⟩
    · push Not at hnorm
      obtain ⟨M₁, hstep⟩ := exists_elementaryCarryStep_of_exists_le hnorm
      have hs : M₁.sum + (p - 1) = M.sum := hstep.sum_add (by omega)
      have hlt : M₁.sum < s := by omega
      obtain ⟨k, L', hnorm', hrest⟩ := ih M₁.sum hlt M₁ rfl
      exact ⟨k + 1, L', hnorm', ElementaryCarrySteps.step hstep hrest⟩

/-- Any sequence of elementary carries normalizing `(0 ⋯ 0 n)_p` to proper base-`p` digits
requires `padicValNat p n !` carries. -/
theorem elementaryCarrySteps_singleton_eq_padicValNat {p c padding n : ℕ} (hp : p.Prime)
    {L' : List ℕ} (h : ElementaryCarrySteps p c (n :: List.replicate padding 0) L')
    (hnorm : ∀ d ∈ L', d < p) :
    c = padicValNat p n ! := by
  rw [h.length_eq_normalizeCarries hp.two_le hnorm, normalizeCarries_cons_replicate_zero hp]

/-! ### Digitwise Carries for `a * n + b` and `(3, 2)`-Raney Carry Formula -/

/-- Unnormalized little-endian base-`p` digit list for `a * n + b`, scaling each base-`p` digit of
`n` by `a` and adding `b` to the units digit (represented as `[b]` when `n = 0`). -/
def linPreDigits (p a b n : ℕ) : List ℕ :=
  match Nat.digits p n with
  | [] => [b]
  | d₀ :: ds => (a * d₀ + b) :: ds.map (a * ·)

/-- Definitional expansion of `linPreDigits`. -/
theorem linPreDigits_def (p a b n : ℕ) :
    linPreDigits p a b n =
      match Nat.digits p n with
      | [] => [b]
      | d₀ :: ds => (a * d₀ + b) :: ds.map (a * ·) :=
  rfl

/-- At `n = 0`, `linPreDigits p a b 0 = [b]`. -/
@[simp]
theorem linPreDigits_zero (p a b : ℕ) : linPreDigits p a b 0 = [b] := by
  simp [linPreDigits_def]

/-- `linPreDigits p a b n` always represents `a * n + b` in base `p`. -/
theorem ofDigits_linPreDigits (p a b n : ℕ) :
    Nat.ofDigits p (linPreDigits p a b n) = a * n + b := by
  rw [linPreDigits_def]
  cases hdig : Nat.digits p n with
  | nil =>
    have hn : n = 0 := Nat.digits_eq_nil_iff_eq_zero.mp hdig
    subst hn
    simp
  | cons d₀ ds =>
    dsimp only
    have hof : d₀ + p * Nat.ofDigits p ds = n := by
      rw [← Nat.ofDigits_cons, ← hdig, Nat.ofDigits_digits]
    rw [Nat.ofDigits_cons, ← Nat.mul_ofDigits, ← hof]
    ring

private lemma sum_map_mul_left (a : ℕ) :
    ∀ l : List ℕ, (l.map (a * ·)).sum = a * l.sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul_left a xs]
    ring

/-- The digit sum of `linPreDigits p a b n` is `a * (Nat.digits p n).sum + b`. -/
theorem sum_linPreDigits (p a b n : ℕ) :
    (linPreDigits p a b n).sum = a * (Nat.digits p n).sum + b := by
  rw [linPreDigits_def]
  cases hdig : Nat.digits p n with
  | nil => simp
  | cons d₀ ds =>
    dsimp only
    simp only [List.sum_cons, sum_map_mul_left]
    ring

/-- The digitwise carry count `c_p(a * n + b)`: number of elementary carries needed to normalize
`linPreDigits p a b n` to the proper base-`p` expansion of `a * n + b`. -/
def linearCarryCount (p a b n : ℕ) : ℕ :=
  normalizeCarries p (linPreDigits p a b n)

/-- Definitional expansion of `linearCarryCount`. -/
theorem linearCarryCount_def (p a b n : ℕ) :
    linearCarryCount p a b n = normalizeCarries p (linPreDigits p a b n) :=
  rfl

/-- At `n = 0`, `linearCarryCount p a b 0 = normalizeCarries p [b]`. -/
@[simp]
theorem linearCarryCount_zero_right (p a b : ℕ) :
    linearCarryCount p a b 0 = normalizeCarries p [b] := by
  simp [linearCarryCount_def]

/-- At `a = 0`, `linearCarryCount p 0 b n = normalizeCarries p [b]`. -/
@[simp]
theorem linearCarryCount_zero_left (p b n : ℕ) :
    linearCarryCount p 0 b n = normalizeCarries p [b] := by
  rw [linearCarryCount_def, linPreDigits_def]
  cases Nat.digits p n with
  | nil => rfl
  | cons d₀ ds =>
    dsimp only
    have hmap : ds.map (0 * ·) = List.replicate ds.length 0 := by
      simp [List.map_const']
    rw [Nat.zero_mul, Nat.zero_add, hmap,
      show b :: List.replicate ds.length 0 = [b] ++ List.replicate ds.length 0 from rfl,
      normalizeCarries_append_replicate_zero]

/-- Exact digit-sum conservation law for `linearCarryCount` in base `p ≥ 2`:
`(p - 1) * c_p(a * n + b) + s_p(a * n + b) = a * s_p(n) + b`. -/
theorem sub_one_mul_linearCarryCount_add_sum_digits {p : ℕ} (hp : 2 ≤ p) (a b n : ℕ) :
    (p - 1) * linearCarryCount p a b n + (Nat.digits p (a * n + b)).sum =
      a * (Nat.digits p n).sum + b := by
  rw [linearCarryCount_def]
  have h := sub_one_mul_normalizeCarries_add_sum_digits hp (linPreDigits p a b n)
  rwa [ofDigits_linPreDigits, sum_linPreDigits] at h

/-- Digit-sum upper bound `(Nat.digits p (a * n + b)).sum ≤ a * (Nat.digits p n).sum + b` for
`2 ≤ p`. -/
theorem sum_digits_linear_le {p : ℕ} (hp : 2 ≤ p) (a b n : ℕ) :
    (Nat.digits p (a * n + b)).sum ≤ a * (Nat.digits p n).sum + b := by
  have h := sub_one_mul_linearCarryCount_add_sum_digits hp a b n
  omega

/-- Subtractive digit-sum formula for `linearCarryCount` in base `p ≥ 2`. -/
theorem sub_one_mul_linearCarryCount {p : ℕ} (hp : 2 ≤ p) (a b n : ℕ) :
    (p - 1) * linearCarryCount p a b n =
      a * (Nat.digits p n).sum + b - (Nat.digits p (a * n + b)).sum := by
  have h := sub_one_mul_linearCarryCount_add_sum_digits hp a b n
  omega

/-- Digitwise factorial valuation identity `v_p((a * n + b)!) = a * v_p(n!) + c_p(a * n + b)`. -/
theorem padicValNat_factorial_linear {p : ℕ} (hp : p.Prime) (a b n : ℕ) :
    padicValNat p (a * n + b)! = a * padicValNat p n ! + linearCarryCount p a b n := by
  have h1 := sub_one_mul_padicValNat_factorial hp (a * n + b)
  have h2 := sub_one_mul_padicValNat_factorial hp n
  have h3 := sub_one_mul_linearCarryCount_add_sum_digits hp.two_le a b n
  have hdn : (Nat.digits p n).sum ≤ n := Nat.digit_sum_le p n
  have hdab : (Nat.digits p (a * n + b)).sum ≤ a * n + b := Nat.digit_sum_le p (a * n + b)
  have hmul :
      (p - 1) * padicValNat p (a * n + b)! =
        (p - 1) * (a * padicValNat p n ! + linearCarryCount p a b n) := by
    have hleft :
        (p - 1) * (a * padicValNat p n ! + linearCarryCount p a b n) =
          a * ((p - 1) * padicValNat p n !) + (p - 1) * linearCarryCount p a b n := by
      ring
    rw [hleft, h1, h2]
    zify [hdn, hdab] at h3 ⊢
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hmul

private lemma normalizeCarriesAux_map_base_mul {p : ℕ} (hp : 2 ≤ p) :
    ∀ (L : List ℕ) (carry : ℕ), (∀ d ∈ L, d < p) → carry < p →
      normalizeCarriesAux p (L.map (p * ·)) carry = L.sum
  | [], carry, _, hc => by simpa using normalizeCarriesAux_nil_eq_zero_of_lt hc
  | d :: ds, carry, hL, hc => by
    have hd : d < p := hL d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < p := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    have hdiv : (p * d + carry) / p = d := by
      rw [Nat.mul_comm p d, Nat.add_comm (d * p) carry, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hc, Nat.zero_add]
    rw [List.map_cons, normalizeCarriesAux_cons hp, hdiv,
      normalizeCarriesAux_map_base_mul hp ds d hds hd, List.sum_cons]

/-- For `2 ≤ p` and `b < p`, multiplying `n` by the base `p` and adding `b` produces
`c_p(p * n + b) = s_p(n)` carries. -/
theorem linearCarryCount_base_mul_add {p : ℕ} (hp : 2 ≤ p) {b : ℕ} (hb : b < p) (n : ℕ) :
    linearCarryCount p p b n = (Nat.digits p n).sum := by
  rw [linearCarryCount_def, linPreDigits_def]
  cases hdig : Nat.digits p n with
  | nil =>
    dsimp only
    rw [List.sum_nil, normalizeCarries_cons hp, Nat.div_eq_of_lt hb, Nat.zero_add,
      normalizeCarriesAux_nil_zero]
  | cons d₀ ds =>
    dsimp only
    have hmem : ∀ x ∈ d₀ :: ds, x < p := fun x hx ↦ Nat.digits_lt_base hp (hdig ▸ hx)
    have hd₀ : d₀ < p := hmem d₀ List.mem_cons_self
    have hds : ∀ x ∈ ds, x < p := fun x hx ↦ hmem x (List.mem_cons_of_mem d₀ hx)
    have hdiv : (p * d₀ + b) / p = d₀ := by
      rw [Nat.mul_comm p d₀, Nat.add_comm (d₀ * p) b, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [normalizeCarries_def, normalizeCarriesAux_cons hp, Nat.add_zero, hdiv,
      normalizeCarriesAux_map_base_mul hp ds d₀ hds hd₀, List.sum_cons]

/-- For `2 ≤ p`, adding `1` to `n` in base `p` produces `c_p(n + 1) = padicValNat p (n + 1)`
carries. -/
theorem linearCarryCount_one_one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    linearCarryCount p 1 1 n = padicValNat p (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hmod : n % p = p - 1
    · have hndvd : n + 1 = p * (n / p + 1) := by
        have hdiv := Nat.div_add_mod n p
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdiv_lt : n / p < n := by
        refine Nat.div_lt_self ?_ hp
        rcases eq_or_ne n 0 with rfl | hn0
        · simp at hmod
          omega
        · exact Nat.pos_of_ne_zero hn0
      have hnpos : n ≠ 0 := by
        intro h0
        subst h0
        simp at hmod
        omega
      have hval : padicValNat p (n + 1) = padicValNat p (n / p + 1) + 1 := by
        simp only [Nat.padicValNat_def]
        rw [hndvd, multiplicity_base_mul hp (Nat.succ_ne_zero _)]
      have hcarry : linearCarryCount p 1 1 n = 1 + linearCarryCount p 1 1 (n / p) := by
        rw [linearCarryCount_def, linPreDigits_def,
          Nat.digits_def' hp (Nat.pos_of_ne_zero hnpos)]
        dsimp only
        rw [Nat.one_mul, hmod, show p - 1 + 1 = p by omega, normalizeCarries_def,
          normalizeCarriesAux_cons hp, Nat.add_zero, Nat.div_self (by omega)]
        congr 1
        have hmap : (Nat.digits p (n / p)).map (1 * ·) = Nat.digits p (n / p) := by simp
        rw [hmap, linearCarryCount_def, normalizeCarries_def]
        cases hq : Nat.digits p (n / p) with
        | nil =>
          have hq0 : n / p = 0 := Nat.digits_eq_nil_iff_eq_zero.mp hq
          rw [hq0, linPreDigits_zero, normalizeCarriesAux_nil_eq_zero_of_lt (by omega : 1 < p),
            ← normalizeCarries_def, normalizeCarries_cons hp, Nat.div_eq_of_lt (by omega : 1 < p),
            Nat.zero_add, normalizeCarriesAux_nil_zero]
        | cons q₀ qs =>
          rw [linPreDigits_def, hq]
          dsimp only
          rw [Nat.one_mul, normalizeCarriesAux_cons hp, normalizeCarriesAux_cons hp, Nat.add_zero]
          simp
      rw [hcarry, ih (n / p) hdiv_lt, hval, Nat.add_comm]
    · have hndvd : ¬ p ∣ n + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hm := Nat.mod_lt n (by omega : 0 < p)
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
        intro h0
        have hlt : n % p + 1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt] at h0
        omega
      have hval : padicValNat p (n + 1) = 0 := by
        simp only [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
        exact Or.inr (Or.inr hndvd)
      have hcarry : linearCarryCount p 1 1 n = 0 := by
        rw [linearCarryCount_def, linPreDigits_def]
        rcases eq_or_ne n 0 with rfl | hnpos
        · simp [normalizeCarries_cons hp, Nat.div_eq_of_lt (by omega : 1 < p)]
        · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hnpos)]
          dsimp only
          rw [Nat.one_mul, normalizeCarries_cons hp]
          have hm : n % p + 1 < p := by
            have := Nat.mod_lt n (by omega : 0 < p)
            omega
          rw [Nat.div_eq_of_lt hm, Nat.zero_add]
          have hmap : (Nat.digits p (n / p)).map (1 * ·) = Nat.digits p (n / p) := by simp
          rw [hmap, ← normalizeCarries_def]
          exact normalizeCarries_digits p (n / p)
      rw [hcarry, hval]

/-- Additive carry formula for `padicValNat p (tt n)`. -/
theorem padicValNat_tt_add_carry {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (tt n) + linearCarryCount p 2 1 n + linearCarryCount p 1 1 n =
      linearCarryCount p 3 1 n := by
  have hv := padicValNat_tt_add hp n
  have h3 := padicValNat_factorial_linear hp 3 1 n
  have h2 := padicValNat_factorial_linear hp 2 1 n
  have h1 := padicValNat_factorial_linear hp 1 1 n
  rw [Nat.one_mul] at h1
  omega

/-- Subtractive carry formula for `padicValNat p (tt n)`. -/
theorem padicValNat_tt_eq_carry {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (tt n) =
      linearCarryCount p 3 1 n - linearCarryCount p 2 1 n - linearCarryCount p 1 1 n := by
  have h := padicValNat_tt_add_carry hp n
  omega

/-- Integer-cast carry formula for `padicValNat p (tt n)`. -/
theorem intCast_padicValNat_tt_eq_carry {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p (tt n) : ℤ) =
      (linearCarryCount p 3 1 n : ℤ) - linearCarryCount p 2 1 n - linearCarryCount p 1 1 n := by
  have h := padicValNat_tt_add_carry hp n
  omega

/-- Exact base-`p` digit-sum identity for `padicValNat p (tt n)` over `ℕ`:
`(p - 1) * v_p(TT_n) + s_p(3n + 1) + 1 = s_p(2n + 1) + s_p(n + 1)`. -/
theorem sub_one_mul_padicValNat_tt_add_sum_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p (tt n) + (Nat.digits p (3 * n + 1)).sum + 1 =
      (Nat.digits p (2 * n + 1)).sum + (Nat.digits p (n + 1)).sum := by
  have h := congrArg ((p - 1) * ·) (padicValNat_tt_add hp n)
  rw [Nat.mul_add, Nat.mul_add,
    sub_one_mul_padicValNat_factorial hp (2 * n + 1),
    sub_one_mul_padicValNat_factorial hp (n + 1),
    sub_one_mul_padicValNat_factorial hp (3 * n + 1)] at h
  have h3 : (Nat.digits p (3 * n + 1)).sum ≤ 3 * n + 1 := Nat.digit_sum_le p (3 * n + 1)
  have h2 : (Nat.digits p (2 * n + 1)).sum ≤ 2 * n + 1 := Nat.digit_sum_le p (2 * n + 1)
  have h1 : (Nat.digits p (n + 1)).sum ≤ n + 1 := Nat.digit_sum_le p (n + 1)
  omega

/-- Integer digit-sum formula for `(p - 1) * padicValNat p (tt n)`. -/
theorem sub_one_mul_padicValNat_tt {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p - 1 : ℕ) : ℤ) * padicValNat p (tt n) =
      (Nat.digits p (2 * n + 1)).sum + (Nat.digits p (n + 1)).sum -
        (Nat.digits p (3 * n + 1)).sum - 1 := by
  have h := sub_one_mul_padicValNat_tt_add_sum_digits hp n
  omega

/-- For any prime `p`, `¬ p ∣ tt n` if and only if `padicValNat p (tt n) = 0`. -/
theorem not_dvd_tt_iff_padicValNat_eq_zero {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ tt n ↔ padicValNat p (tt n) = 0 := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  simp [hp.ne_one, tt_ne_zero n]

/-- For any prime `p`, `p ∣ tt n` if and only if `0 < padicValNat p (tt n)`. -/
theorem dvd_tt_iff_pos_padicValNat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ∣ tt n ↔ 0 < padicValNat p (tt n) := by
  rw [Nat.pos_iff_ne_zero, ← not_iff_not, not_not, not_dvd_tt_iff_padicValNat_eq_zero hp]

/-- Carry criterion for `¬ p ∣ tt n`: `c_p(3n + 1) = c_p(2n + 1) + c_p(n + 1)`. -/
theorem not_dvd_tt_iff_carry {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ tt n ↔
      linearCarryCount p 3 1 n = linearCarryCount p 2 1 n + linearCarryCount p 1 1 n := by
  have h := padicValNat_tt_add_carry hp n
  rw [not_dvd_tt_iff_padicValNat_eq_zero hp]
  omega

/-- Digit-sum criterion for `¬ p ∣ tt n`: `s_p(3n + 1) + 1 = s_p(2n + 1) + s_p(n + 1)`. -/
theorem not_dvd_tt_iff_sum_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ tt n ↔
      (Nat.digits p (3 * n + 1)).sum + 1 =
        (Nat.digits p (2 * n + 1)).sum + (Nat.digits p (n + 1)).sum := by
  have h := sub_one_mul_padicValNat_tt_add_sum_digits hp n
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [not_dvd_tt_iff_padicValNat_eq_zero hp]
  constructor
  · intro hv
    rw [hv, Nat.mul_zero, Nat.zero_add] at h
    exact h
  · intro hs
    have hmul : (p - 1) * padicValNat p (tt n) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul with h0 | hv
    · omega
    · exact hv

/-! ### Benchmark Evaluations -/

example :
    ([tt 0, tt 1, tt 2, tt 3, tt 4, tt 5, tt 6, tt 7, tt 8] : List ℕ) =
      [1, 2, 7, 30, 143, 728, 3876, 21318, 120175] := by
  simp

example :
    padicValNat 2 (tt 5) = 3 ∧
      linearCarryCount 3 3 1 4 = 2 ∧
      normalizeCarries 2 [5] = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tt_five, Nat.padicValNat_def, show (728 : ℕ) = 2 ^ 3 * 91 by decide,
      multiplicity_base_pow_mul (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide)]
  · rw [linearCarryCount_base_mul_add (by decide) (by decide),
      Nat.digits_def' (by decide) (by decide), Nat.digits_of_lt 3 1 (by decide) (by decide)]
    decide
  · rw [normalizeCarries_cons (by decide), normalizeCarriesAux_nil_of_pos (by decide) (by decide),
      normalizeCarriesAux_nil_of_pos (by decide) (by decide)]
    simp

end Papers.arxiv_2609_25742
