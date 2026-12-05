module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marques, "A Neighboring-Denominator
   Variant of the Erdős--Mahler Conjecture", arXiv:2608.26455,
   https://arxiv.org/abs/2608.26455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Tactic.Positivity

/-!
# Continued-Fraction Identities

This file establishes the standard continued-fraction convergent identities and Diophantine
approximation bounds needed for Diego Marques's paper *"A Neighboring-Denominator Variant of the
Erdős--Mahler Conjecture"* (`arXiv:2608.26455`). All statements are formulated directly in terms
of the reduced rational convergents `ξ.convergent n : ℚ`.

## Main declarations

* `Papers.arxiv_2608_26455.convergent_det_eq`: determinant identity
  `p_{n+1} * q_n - p_n * q_{n+1} = (-1)^n` for consecutive convergents of an irrational `ξ`.
* `Papers.arxiv_2608_26455.coprime_convergent_num_den`: coprimality of `|p_n|` and `q_n`.
* `Papers.arxiv_2608_26455.coprime_convergent_den_succ`: coprimality of consecutive
  denominators `q_n` and `q_{n+1}` for irrational `ξ`.
* `Papers.arxiv_2608_26455.abs_sub_convergent_pos`: strict positivity `0 < |ξ - p_n / q_n|`.
* `Papers.arxiv_2608_26455.abs_sub_convergent_lt`: strict upper approximation bound
  `|ξ - p_n / q_n| < 1 / (q_n * q_{n+1})`.
* `Papers.arxiv_2608_26455.abs_mul_den_sub_num_lt`: cleared-denominator approximation bound
  `|q_n * ξ - p_n| < 1 / q_{n+1}`.
* `Papers.arxiv_2608_26455.two_le_convergent_den_of_two_le`: lower bound `2 ≤ q_n` for `2 ≤ n`.
* `Papers.arxiv_2608_26455.three_le_convergent_den_succ_of_two_le`: lower bound `3 ≤ q_{n+1}` for
  `2 ≤ n`.
* `Papers.arxiv_2608_26455.convergent_num_natAbs_le`: linear numerator bound
  `|p_n| ≤ (|ξ| + 1) * q_n`.

## Source correspondence

* Subsection "Continued-fraction identities" of `05SET.tex` (`eq:det`, `eq:coprime`, `eq:approx`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26455

/-- Determinant identity `p_{n+1} q_n - p_n q_{n+1} = (-1)^n` for consecutive convergents of an
irrational real number `ξ`. -/
theorem convergent_det_eq {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    (ξ.convergent (n + 1)).num * ((ξ.convergent n).den : ℤ) -
      (ξ.convergent n).num * ((ξ.convergent (n + 1)).den : ℤ) = (-1 : ℤ) ^ n := by
  have hdet : (GenContFract.of ξ).nums n * (GenContFract.of ξ).dens (n + 1) -
      (GenContFract.of ξ).dens n * (GenContFract.of ξ).nums (n + 1) = (-1 : ℝ) ^ (n + 1) :=
    (SimpContFract.of ξ).determinant (hξ.not_of_terminatedAt n)
  rw [← Real.num_convergent, ← Real.num_convergent,
    ← Real.den_convergent, ← Real.den_convergent] at hdet
  have hdet' := congr_arg Neg.neg hdet
  rw [neg_sub, mul_comm _ ((ξ.convergent (n + 1)).num : ℝ), pow_succ, mul_neg_one, neg_neg]
    at hdet'
  exact_mod_cast hdet'

/-- The numerator and denominator of every convergent `ξ.convergent n` are coprime. -/
theorem coprime_convergent_num_den (ξ : ℝ) (n : ℕ) :
    Nat.Coprime (ξ.convergent n).num.natAbs (ξ.convergent n).den :=
  (ξ.convergent n).reduced

/-- Consecutive convergent denominators of an irrational real number `ξ` are coprime. -/
theorem coprime_convergent_den_succ {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    Nat.Coprime (ξ.convergent n).den (ξ.convergent (n + 1)).den := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (ξ.convergent n).den (ξ.convergent (n + 1)).den
  have hd1 : (d : ℤ) ∣ ((ξ.convergent n).den : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ ((ξ.convergent (n + 1)).den : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hd : (d : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← convergent_det_eq hξ n]
    exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hd_one : d ∣ 1 := by
    have h := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_pow] using h
  exact Nat.eq_one_of_dvd_one hd_one

/-- Every convergent of an irrational real number `ξ` differs strictly from `ξ`. -/
theorem abs_sub_convergent_pos {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    0 < |ξ - ξ.convergent n| :=
  abs_pos.mpr (sub_ne_zero.mpr (hξ.ne_rat (ξ.convergent n)))

/-- Strict upper bound `|ξ - p_n / q_n| < 1 / (q_n * q_{n+1})` for an irrational real number
`ξ`. -/
theorem abs_sub_convergent_lt {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |ξ - ξ.convergent n| <
      1 / (((ξ.convergent n).den : ℝ) * ((ξ.convergent (n + 1)).den : ℝ)) := by
  refine lt_of_le_of_ne (Real.abs_sub_convergent_le ξ n) fun heq ↦ ?_
  have hnonneg : (0 : ℝ) ≤ 1 / (((ξ.convergent n).den : ℝ) * ((ξ.convergent (n + 1)).den : ℝ)) := by
    positivity
  rcases abs_eq hnonneg |>.mp heq with hpos | hneg
  · refine hξ.ne_rat (ξ.convergent n +
        1 / (((ξ.convergent n).den : ℚ) * ((ξ.convergent (n + 1)).den : ℚ))) ?_
    push_cast
    exact eq_add_of_sub_eq' hpos
  · refine hξ.ne_rat (ξ.convergent n -
        1 / (((ξ.convergent n).den : ℚ) * ((ξ.convergent (n + 1)).den : ℚ))) ?_
    push_cast
    rw [sub_eq_add_neg]
    exact eq_add_of_sub_eq' hneg

/-- Cleared-denominator approximation bound `|q_n * ξ - p_n| < 1 / q_{n+1}` for an irrational
real number `ξ`. -/
theorem abs_mul_den_sub_num_lt {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| <
      1 / ((ξ.convergent (n + 1)).den : ℝ) := by
  have hq : (0 : ℝ) < ((ξ.convergent n).den : ℝ) := by exact_mod_cast (ξ.convergent n).pos
  have hlt := mul_lt_mul_of_pos_left (abs_sub_convergent_lt hξ n) hq
  have hmul : ((ξ.convergent n).den : ℝ) * (ξ.convergent n : ℝ) =
      ((ξ.convergent n).num : ℝ) := by
    exact_mod_cast (by rw [mul_comm, Rat.mul_den_eq_num] :
      ((ξ.convergent n).den : ℚ) * (ξ.convergent n) = ((ξ.convergent n).num : ℚ))
  have hlhs : ((ξ.convergent n).den : ℝ) * |ξ - (ξ.convergent n : ℝ)| =
      |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| := by
    calc ((ξ.convergent n).den : ℝ) * |ξ - (ξ.convergent n : ℝ)|
        = |((ξ.convergent n).den : ℝ)| * |ξ - (ξ.convergent n : ℝ)| := by rw [abs_of_pos hq]
      _ = |((ξ.convergent n).den : ℝ) * (ξ - (ξ.convergent n : ℝ))| := (abs_mul _ _).symm
      _ = |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| := by rw [mul_sub, hmul]
  have hrhs : ((ξ.convergent n).den : ℝ) *
      (1 / (((ξ.convergent n).den : ℝ) * ((ξ.convergent (n + 1)).den : ℝ))) =
      1 / ((ξ.convergent (n + 1)).den : ℝ) := by
    rw [mul_one_div, div_mul_eq_div_div, div_self hq.ne']
  rwa [hlhs, hrhs] at hlt

/-- For an irrational real number `ξ` and `n ≥ 2`, the convergent denominator satisfies
`2 ≤ q_n`. -/
theorem two_le_convergent_den_of_two_le {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ (ξ.convergent n).den := by
  have hfib : 2 ≤ Nat.fib (n + 1) := by
    calc 2 = Nat.fib 3 := by simp [Nat.fib_add_two]
      _ ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.succ_le_succ hn)
  exact hfib.trans (Real.fib_succ_le_den_convergent hξ n)

/-- For an irrational real number `ξ` and `n ≥ 2`, the next convergent denominator satisfies
`3 ≤ q_{n+1}`. -/
theorem three_le_convergent_den_succ_of_two_le {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 2 ≤ n) :
    3 ≤ (ξ.convergent (n + 1)).den := by
  have hfib : 3 ≤ Nat.fib (n + 2) := by
    calc 3 = Nat.fib 4 := by simp [Nat.fib_add_two]
      _ ≤ Nat.fib (n + 2) := Nat.fib_mono (Nat.add_le_add_right hn 2)
  exact hfib.trans (Real.fib_succ_le_den_convergent hξ (n + 1))

/-- Linear growth bound `|p_n| ≤ (|ξ| + 1) * q_n` for the convergent numerators of an irrational
real number `ξ`. -/
theorem convergent_num_natAbs_le {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ((ξ.convergent n).num.natAbs : ℝ) ≤ (|ξ| + 1) * ((ξ.convergent n).den : ℝ) := by
  have hq : (1 : ℝ) ≤ ((ξ.convergent n).den : ℝ) := by
    exact_mod_cast (ξ.convergent n).pos
  have hq' : (1 : ℝ) ≤ ((ξ.convergent (n + 1)).den : ℝ) := by
    exact_mod_cast (ξ.convergent (n + 1)).pos
  have hdiff : |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| <
      ((ξ.convergent n).den : ℝ) := by
    refine (abs_mul_den_sub_num_lt hξ n).trans_le ?_
    exact ((div_le_one (zero_lt_one.trans_le hq')).mpr hq').trans hq
  calc ((ξ.convergent n).num.natAbs : ℝ)
      = |((ξ.convergent n).num : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    _ = |((ξ.convergent n).den : ℝ) * ξ -
          (((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ))| := by
        ring_nf
    _ ≤ |((ξ.convergent n).den : ℝ) * ξ| +
          |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| := abs_sub _ _
    _ ≤ ((ξ.convergent n).den : ℝ) * |ξ| + ((ξ.convergent n).den : ℝ) := by
        rw [abs_mul, abs_of_nonneg (zero_le_one.trans hq)]
        exact add_le_add le_rfl hdiff.le
    _ = (|ξ| + 1) * ((ξ.convergent n).den : ℝ) := by ring

end Papers.arxiv_2608_26455
