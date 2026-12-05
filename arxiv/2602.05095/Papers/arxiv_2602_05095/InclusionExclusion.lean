module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Chris Cummins, Ben Eltschig,
   Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather,
   Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex
   Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang, "Dead ends
   in square-free digit walks", arXiv:2602.05095 (v2), https://arxiv.org/abs/2602.05095. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.DigitWalk.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2602_05095.LocalObstruction

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Inclusion-Exclusion Framework, Residue Counting, and Explicit Dead-End Examples

Formalizes the Möbius square-free indicator, the base-$b$ and decimal dead-end indicator
identities, the counting functions $D_b(X)$, $D(X)$, $Q_{b,S}(X)$, and $Q_S(X)$, the exact digit
inclusion-exclusion identity, elementary residue-class counting in $[1, X]$, and the explicit
square-free digit walk and dead-end examples (including Miller et al.'s decimal dead end
$N = 231546210170694222$) from Evan Chen et al., *Dead ends in square-free digit walks*
(`arXiv:2602.05095v2`, `main.tex`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `moebius_sq_eq_ite_squarefree`, `moebius_sq_real_eq_ite_squarefree`:
  square-free indicator identity $\mu(n)^2 = \mathbf{1}_{n\text{ square-free}}$.
- `isSquarefreeDeadEnd_indicator_eq_moebius_prod`,
  `isSquarefreeDeadEnd_indicator_real_eq_moebius_prod`,
  `isSquarefreeDeadEnd_ten_indicator_eq_moebius_prod`,
  `isSquarefreeDeadEnd_ten_indicator_real_eq_moebius_prod`:
  dead-end indicator identity in base $b$ and base $10$.
- `deadEndCount`, `decimalDeadEndCount`, `simultaneousSquarefreeCount`,
  `decimalSimultaneousSquarefreeCount`, `deadEndCount_le_floor`,
  `simultaneousSquarefreeCount_le_floor`, `simultaneousSquarefreeCount_eq_sum_moebius`,
  `simultaneousSquarefreeCount_real_eq_sum_moebius`:
  dead-end and simultaneous square-free counting functions and their Möbius-sum formulas.
- `deadEndCount_eq_sum_powerset`, `deadEndCount_real_eq_sum_powerset`,
  `decimalDeadEndCount_eq_sum_powerset`, `decimalDeadEndCount_real_eq_sum_powerset`:
  exact digit inclusion-exclusion identity for $D_b(X)$ and $D(X)$.
- `residueCountInIcc`, `residueCountInIcc_eq`, `abs_residueCountInIcc_sub_div_le_one`,
  `residueCountInIcc_le_div_add_one`, `div_sub_one_le_residueCountInIcc`,
  `card_filter_zmod_mem_eq_sum`, `abs_card_filter_zmod_mem_sub_le`:
  elementary counting of residue classes modulo $M$ in $[1, X]$.
- `not_squarefree_fiftySix`, `squarefree_fiftyOne`, `not_squarefree_fiveHundredThirteen`,
  `squarefree_fiveHundredNineteen`, `isSquarefreeDeadEnd_ten_millerExample`,
  `one_le_decimalDeadEndCount_millerExample`:
  concrete square-free digit walk steps and Miller et al.'s explicit decimal dead end.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.05095v2`):
- **Section 1**: concrete walk steps from $N = 5$, counting function $D(X)$, and Miller et al.'s
  explicit dead end $N = 231546210170694222$.
- **Section 2** (`\eqref{sqrfree}`): Möbius square-free indicator and residue-class counting
  $\#\{1 \le n \le X : n \equiv a \pmod M\} = X/M + O(1)$.
- **Section 2.1–2.2** (`\label{prop:IE}`, `\eqref{QSX}`): dead-end indicator identity,
  simultaneous square-free count $Q_S(X)$, and exact digit inclusion-exclusion.
- **Section 2.4**: base-$b$ dead-end indicator and inclusion-exclusion identity for $D_b(X)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05095

open Finset PaperLib

/-- Decidability of `Nat.IsSquarefreeDeadEnd b n` via its bounded-digit characterization. -/
scoped instance instDecidableIsSquarefreeDeadEnd (b n : ℕ) :
    Decidable (Nat.IsSquarefreeDeadEnd b n) :=
  decidable_of_iff (Squarefree n ∧ ∀ d < b, ¬ Squarefree (b * n + d))
    Nat.isSquarefreeDeadEnd_iff.symm

/-! ### Möbius Square-Free Indicator and Dead-End Indicator Identity -/

section IndicatorIdentities

/-- The square of the Möbius function is the integer-valued indicator of square-freeness. -/
theorem moebius_sq_eq_ite_squarefree (n : ℕ) :
    (ArithmeticFunction.moebius n : ℤ) ^ 2 = if Squarefree n then 1 else 0 := by
  simpa using (ArithmeticFunction.moebius_sq (n := n))

/-- The square of the Möbius function is the real-valued indicator of square-freeness. -/
theorem moebius_sq_real_eq_ite_squarefree (n : ℕ) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 = if Squarefree n then 1 else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (moebius_sq_eq_ite_squarefree n)
  simpa [apply_ite] using h

/-- Base-`b` dead-end indicator identity over `ℤ`: `n` is a base-`b` square-free dead end iff
`μ(n)^2 * ∏_{d < b} (1 - μ(b*n + d)^2) = 1`, and the product equals `0` otherwise. -/
theorem isSquarefreeDeadEnd_indicator_eq_moebius_prod (b n : ℕ) :
    (if Nat.IsSquarefreeDeadEnd b n then (1 : ℤ) else 0) =
      (ArithmeticFunction.moebius n : ℤ) ^ 2 *
        ∏ d ∈ baseDigits b, (1 - (ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2) := by
  by_cases hn : Squarefree n
  · have hμn : (ArithmeticFunction.moebius n : ℤ) ^ 2 = 1 :=
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn
    by_cases hall : ∀ d < b, ¬ Squarefree (b * n + d)
    · have hde : Nat.IsSquarefreeDeadEnd b n := Nat.isSquarefreeDeadEnd_iff.mpr ⟨hn, hall⟩
      simp only [hde, ↓reduceIte, hμn, one_mul]
      refine (Finset.prod_eq_one fun d hd ↦ ?_).symm
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hall d (mem_baseDigits.mp hd))]
      norm_num
    · have hnde : ¬ Nat.IsSquarefreeDeadEnd b n := by
        rw [Nat.isSquarefreeDeadEnd_iff]
        exact fun h ↦ hall h.2
      push Not at hall
      rcases hall with ⟨d, hdb, hsqd⟩
      simp only [hnde, ↓reduceIte, hμn, one_mul]
      refine (Finset.prod_eq_zero (mem_baseDigits.mpr hdb) ?_).symm
      rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsqd, sub_self]
  · have hnde : ¬ Nat.IsSquarefreeDeadEnd b n := fun h ↦ hn h.squarefree
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnde,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
    norm_num

/-- Base-`b` dead-end indicator identity over `ℝ`. -/
theorem isSquarefreeDeadEnd_indicator_real_eq_moebius_prod (b n : ℕ) :
    (if Nat.IsSquarefreeDeadEnd b n then (1 : ℝ) else 0) =
      (ArithmeticFunction.moebius n : ℝ) ^ 2 *
        ∏ d ∈ baseDigits b, (1 - (ArithmeticFunction.moebius (b * n + d) : ℝ) ^ 2) := by
  have h := congrArg (Int.cast (R := ℝ)) (isSquarefreeDeadEnd_indicator_eq_moebius_prod b n)
  simpa [apply_ite] using h

/-- Decimal dead-end indicator identity over `ℤ`. -/
theorem isSquarefreeDeadEnd_ten_indicator_eq_moebius_prod (n : ℕ) :
    (if Nat.IsSquarefreeDeadEnd 10 n then (1 : ℤ) else 0) =
      (ArithmeticFunction.moebius n : ℤ) ^ 2 *
        ∏ d ∈ decimalDigits, (1 - (ArithmeticFunction.moebius (10 * n + d) : ℤ) ^ 2) :=
  isSquarefreeDeadEnd_indicator_eq_moebius_prod 10 n

/-- Decimal dead-end indicator identity over `ℝ`. -/
theorem isSquarefreeDeadEnd_ten_indicator_real_eq_moebius_prod (n : ℕ) :
    (if Nat.IsSquarefreeDeadEnd 10 n then (1 : ℝ) else 0) =
      (ArithmeticFunction.moebius n : ℝ) ^ 2 *
        ∏ d ∈ decimalDigits, (1 - (ArithmeticFunction.moebius (10 * n + d) : ℝ) ^ 2) :=
  isSquarefreeDeadEnd_indicator_real_eq_moebius_prod 10 n

end IndicatorIdentities

/-! ### Counting Functions and Exact Digit Inclusion-Exclusion -/

section CountingAndInclusionExclusion

/-- The number of base-`b` square-free dead ends `n` satisfying `1 ≤ n ≤ X`. -/
noncomputable def deadEndCount (b : ℕ) (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter (Nat.IsSquarefreeDeadEnd b)).card

theorem deadEndCount_def (b : ℕ) (X : ℝ) :
    deadEndCount b X = ((Finset.Icc 1 ⌊X⌋₊).filter (Nat.IsSquarefreeDeadEnd b)).card := by
  rfl

@[simp]
theorem deadEndCount_zero (b : ℕ) : deadEndCount b 0 = 0 := by
  simp [deadEndCount_def]

/-- The number of decimal square-free dead ends `n` satisfying `1 ≤ n ≤ X`. -/
noncomputable abbrev decimalDeadEndCount (X : ℝ) : ℕ :=
  deadEndCount 10 X

/-- The number of integers `1 ≤ n ≤ X` such that `n` and every `b * n + d` (`d ∈ S`) are
square-free. -/
noncomputable def simultaneousSquarefreeCount (b : ℕ) (S : Finset ℕ) (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)).card

theorem simultaneousSquarefreeCount_def (b : ℕ) (S : Finset ℕ) (X : ℝ) :
    simultaneousSquarefreeCount b S X =
      ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
        Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)).card := by
  rfl

@[simp]
theorem simultaneousSquarefreeCount_zero (b : ℕ) (S : Finset ℕ) :
    simultaneousSquarefreeCount b S 0 = 0 := by
  simp [simultaneousSquarefreeCount_def]

/-- The number of integers `1 ≤ n ≤ X` such that `n` and every `10 * n + d` (`d ∈ S`) are
square-free. -/
noncomputable abbrev decimalSimultaneousSquarefreeCount (S : Finset ℕ) (X : ℝ) : ℕ :=
  simultaneousSquarefreeCount 10 S X

/-- Trivial upper bound `deadEndCount b X ≤ ⌊X⌋₊`. -/
theorem deadEndCount_le_floor (b : ℕ) (X : ℝ) : deadEndCount b X ≤ ⌊X⌋₊ := by
  rw [deadEndCount_def]
  calc ((Finset.Icc 1 ⌊X⌋₊).filter (Nat.IsSquarefreeDeadEnd b)).card
      ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊X⌋₊ := by rw [Nat.card_Icc]; omega

/-- Trivial upper bound `simultaneousSquarefreeCount b S X ≤ ⌊X⌋₊`. -/
theorem simultaneousSquarefreeCount_le_floor (b : ℕ) (S : Finset ℕ) (X : ℝ) :
    simultaneousSquarefreeCount b S X ≤ ⌊X⌋₊ := by
  rw [simultaneousSquarefreeCount_def]
  calc ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦
        Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)).card
      ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊X⌋₊ := by rw [Nat.card_Icc]; omega

private theorem simultaneousSquarefree_indicator_eq_moebius_prod (b : ℕ) (S : Finset ℕ) (n : ℕ) :
    (if Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d) then (1 : ℤ) else 0) =
      (ArithmeticFunction.moebius n : ℤ) ^ 2 *
        ∏ d ∈ S, (ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2 := by
  by_cases hn : Squarefree n
  · have hμn : (ArithmeticFunction.moebius n : ℤ) ^ 2 = 1 :=
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn
    by_cases hall : ∀ d ∈ S, Squarefree (b * n + d)
    · have hboth : Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d) := ⟨hn, hall⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hboth h, hμn, one_mul]
      refine (Finset.prod_eq_one fun d hd ↦ ?_).symm
      exact ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hall d hd)
    · have hnot : ¬ (Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)) := fun h ↦ hall h.2
      push Not at hall
      rcases hall with ⟨d, hdS, hnsq⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hμn, one_mul]
      refine (Finset.prod_eq_zero hdS ?_).symm
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      norm_num
  · have hnot : ¬ (Squarefree n ∧ ∀ d ∈ S, Squarefree (b * n + d)) := fun h ↦ hn h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
    norm_num

/-- Möbius-sum expression for `simultaneousSquarefreeCount` over `ℤ`. -/
theorem simultaneousSquarefreeCount_eq_sum_moebius (b : ℕ) (S : Finset ℕ) (X : ℝ) :
    (simultaneousSquarefreeCount b S X : ℤ) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.moebius n : ℤ) ^ 2 *
          ∏ d ∈ S, (ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2 := by
  rw [simultaneousSquarefreeCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simpa [apply_ite] using simultaneousSquarefree_indicator_eq_moebius_prod b S n

/-- Möbius-sum expression for `simultaneousSquarefreeCount` over `ℝ`. -/
theorem simultaneousSquarefreeCount_real_eq_sum_moebius (b : ℕ) (S : Finset ℕ) (X : ℝ) :
    (simultaneousSquarefreeCount b S X : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.moebius n : ℝ) ^ 2 *
          ∏ d ∈ S, (ArithmeticFunction.moebius (b * n + d) : ℝ) ^ 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (simultaneousSquarefreeCount_eq_sum_moebius b S X)
  simpa using h

/-- Exact base-`b` digit inclusion-exclusion identity over `ℤ`. -/
theorem deadEndCount_eq_sum_powerset (b : ℕ) (X : ℝ) :
    (deadEndCount b X : ℤ) =
      ∑ S ∈ (baseDigits b).powerset,
        (-1 : ℤ) ^ S.card * (simultaneousSquarefreeCount b S X : ℤ) := by
  have hcard :
      (deadEndCount b X : ℤ) =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (if Nat.IsSquarefreeDeadEnd b n then (1 : ℤ) else 0) := by
    rw [deadEndCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [apply_ite]
  rw [hcard]
  have hstep :
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if Nat.IsSquarefreeDeadEnd b n then (1 : ℤ) else 0) =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ∑ S ∈ (baseDigits b).powerset,
            (-1 : ℤ) ^ S.card *
              ((ArithmeticFunction.moebius n : ℤ) ^ 2 *
                ∏ d ∈ S, (ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [isSquarefreeDeadEnd_indicator_eq_moebius_prod]
    have hprod :
        ∏ d ∈ baseDigits b, (1 - (ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2) =
          ∑ S ∈ (baseDigits b).powerset,
            (-1 : ℤ) ^ S.card * ∏ d ∈ S, (ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2 := by
      have hsub :
          (∏ d ∈ baseDigits b, (1 - (ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2)) =
            ∏ d ∈ baseDigits b, (1 + -((ArithmeticFunction.moebius (b * n + d) : ℤ) ^ 2)) :=
        Finset.prod_congr rfl fun d _ ↦ sub_eq_add_neg _ _
      rw [hsub, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_neg]
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum, simultaneousSquarefreeCount_eq_sum_moebius]

/-- Exact base-`b` digit inclusion-exclusion identity over `ℝ`. -/
theorem deadEndCount_real_eq_sum_powerset (b : ℕ) (X : ℝ) :
    (deadEndCount b X : ℝ) =
      ∑ S ∈ (baseDigits b).powerset,
        (-1 : ℝ) ^ S.card * (simultaneousSquarefreeCount b S X : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (deadEndCount_eq_sum_powerset b X)
  simpa using h

/-- Exact decimal digit inclusion-exclusion identity over `ℤ`. -/
theorem decimalDeadEndCount_eq_sum_powerset (X : ℝ) :
    (decimalDeadEndCount X : ℤ) =
      ∑ S ∈ decimalDigits.powerset,
        (-1 : ℤ) ^ S.card * (decimalSimultaneousSquarefreeCount S X : ℤ) :=
  deadEndCount_eq_sum_powerset 10 X

/-- Exact decimal digit inclusion-exclusion identity over `ℝ`. -/
theorem decimalDeadEndCount_real_eq_sum_powerset (X : ℝ) :
    (decimalDeadEndCount X : ℝ) =
      ∑ S ∈ decimalDigits.powerset,
        (-1 : ℝ) ^ S.card * (decimalSimultaneousSquarefreeCount S X : ℝ) :=
  deadEndCount_real_eq_sum_powerset 10 X

end CountingAndInclusionExclusion

/-! ### Elementary Residue-Class Counting in `[1, X]` -/

section ResidueCounting

/-- The number of integers `1 ≤ n ≤ X` whose residue class modulo `M` equals `a`. -/
noncomputable def residueCountInIcc (M : ℕ) (a : ZMod M) (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) = a).card

theorem residueCountInIcc_def (M : ℕ) (a : ZMod M) (X : ℝ) :
    residueCountInIcc M a X =
      ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) = a).card := by
  rfl

@[simp]
theorem residueCountInIcc_zero (M : ℕ) (a : ZMod M) : residueCountInIcc M a 0 = 0 := by
  simp [residueCountInIcc_def]

/-- Exact closed form for the number of integers in `[1, X]` congruent to `a` modulo `M > 0`. -/
theorem residueCountInIcc_eq {M : ℕ} (hM : 0 < M) (a : ZMod M) (X : ℝ) :
    residueCountInIcc M a X =
      if a.val = 0 then ⌊X⌋₊ / M
      else if a.val ≤ ⌊X⌋₊ % M then ⌊X⌋₊ / M + 1 else ⌊X⌋₊ / M := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have ha_lt : a.val < M := ZMod.val_lt a
  have hcast_eq : ∀ n : ℕ, (n : ZMod M) = a ↔ n % M = a.val := by
    intro n
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast] at hv
    · intro h
      apply ZMod.val_injective M
      rw [ZMod.val_natCast, h]
  rw [residueCountInIcc_def]
  set N := ⌊X⌋₊
  have hdiv : M * (N / M) + N % M = N := Nat.div_add_mod N M
  by_cases ha0 : a.val = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h, ← Finset.card_range (N / M)]
    refine Finset.card_bij (fun n _ ↦ n / M - 1) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, hcast_eq, ha0] at hn
      have hndiv : M * (n / M) = n := by have := Nat.div_add_mod n M; omega
      have hpos : 0 < n / M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hndiv; omega
      have hle_q : n / M ≤ N / M := Nat.div_le_div_right hn.1.2
      rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc, hcast_eq, ha0] at hn₁ hn₂
      have h1 : M * (n₁ / M) = n₁ := by have := Nat.div_add_mod n₁ M; omega
      have h2 : M * (n₂ / M) = n₂ := by have := Nat.div_add_mod n₂ M; omega
      have hp1 : 0 < n₁ / M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h1; omega
      have hp2 : 0 < n₂ / M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h2; omega
      have : n₁ / M = n₂ / M := by omega
      rw [← h1, ← h2, this]
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨M * (k + 1), ?_, by rw [Nat.mul_div_right (k + 1) hM]; omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, hcast_eq, ha0]
      refine ⟨⟨?_, ?_⟩, Nat.mul_mod_right M (k + 1)⟩
      · exact Nat.le_mul_of_pos_left 1 hM |>.trans (Nat.mul_le_mul_left M (Nat.succ_pos k))
      · calc M * (k + 1) ≤ M * (N / M) := Nat.mul_le_mul_left M hk
          _ ≤ M * (N / M) + N % M := Nat.le_add_right _ _
          _ = N := hdiv
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    set m := if a.val ≤ N % M then N / M + 1 else N / M
    rw [← Finset.card_range m]
    refine Finset.card_bij (fun n _ ↦ n / M) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, hcast_eq] at hn
      rw [Finset.mem_range]
      have hle_q : n / M ≤ N / M := Nat.div_le_div_right hn.1.2
      dsimp only [m]
      split_ifs with hle
      · omega
      · have hne : n / M ≠ N / M := by
          intro heq; have := Nat.div_add_mod n M; rw [heq, hn.2] at this; omega
        omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc, hcast_eq] at hn₁ hn₂
      have h1 := Nat.div_add_mod n₁ M
      have h2 := Nat.div_add_mod n₂ M
      rw [heq, hn₁.2, ← hn₂.2] at h1
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨M * k + a.val, ?_, by rw [Nat.mul_add_div hM, Nat.div_eq_of_lt ha_lt, add_zero]⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, hcast_eq]
      refine ⟨⟨by omega, ?_⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]⟩
      have hk_bound : k < N / M ∨ (k = N / M ∧ a.val ≤ N % M) := by
        dsimp only [m] at hk
        split_ifs at hk with hle
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, hle⟩
        · exact Or.inl hk
      rcases hk_bound with hlt | ⟨rfl, hle⟩
      · exact Nat.le_of_lt <|
          calc M * k + a.val < M * k + M := Nat.add_lt_add_left ha_lt _
            _ = M * (k + 1) := by ring
            _ ≤ M * (N / M) := Nat.mul_le_mul_left M hlt
            _ ≤ N := by omega
      · omega

/-- Elementary residue-class count error bound `|#{1 ≤ n ≤ X : n ≡ a (mod M)} - X / M| ≤ 1`. -/
theorem abs_residueCountInIcc_sub_div_le_one {M : ℕ} (hM : 0 < M) (a : ZMod M)
    {X : ℝ} (hX : 0 ≤ X) :
    |(residueCountInIcc M a X : ℝ) - X / (M : ℝ)| ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set N := ⌊X⌋₊
  set q := N / M
  set r := N % M
  have hdiv : M * q + r = N := Nat.div_add_mod N M
  have hr_lt : r < M := Nat.mod_lt N hM
  have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le hX
  have hX_lt_N1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hq_le_div : (q : ℝ) ≤ X / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have hMq_le : (q : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
      have : M * q ≤ N := by omega
      have hcast : ((M * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    linarith
  have hdiv_lt_q1 : X / (M : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hM_pos]
    have hN1_le : (N : ℝ) + 1 ≤ ((q : ℝ) + 1) * (M : ℝ) := by
      have : N + 1 ≤ M * (q + 1) := by
        have hr1 : r + 1 ≤ M := hr_lt
        calc N + 1 = M * q + (r + 1) := by omega
          _ ≤ M * q + M := Nat.add_le_add_left hr1 _
          _ = M * (q + 1) := by ring
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((M * (q + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    linarith
  have hcount_bounds :
      (q : ℝ) ≤ (residueCountInIcc M a X : ℝ) ∧ (residueCountInIcc M a X : ℝ) ≤ (q : ℝ) + 1 := by
    rw [residueCountInIcc_eq hM a X]
    split_ifs <;> push_cast <;> constructor <;> linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Upper bound `#{1 ≤ n ≤ X : n ≡ a (mod M)} ≤ X / M + 1`. -/
theorem residueCountInIcc_le_div_add_one {M : ℕ} (hM : 0 < M) (a : ZMod M)
    {X : ℝ} (hX : 0 ≤ X) :
    (residueCountInIcc M a X : ℝ) ≤ X / (M : ℝ) + 1 := by
  have h := (abs_sub_le_iff.mp (abs_residueCountInIcc_sub_div_le_one hM a hX)).1
  linarith

/-- Lower bound `X / M - 1 ≤ #{1 ≤ n ≤ X : n ≡ a (mod M)}`. -/
theorem div_sub_one_le_residueCountInIcc {M : ℕ} (hM : 0 < M) (a : ZMod M)
    {X : ℝ} (hX : 0 ≤ X) :
    X / (M : ℝ) - 1 ≤ (residueCountInIcc M a X : ℝ) := by
  have h := (abs_sub_le_iff.mp (abs_residueCountInIcc_sub_div_le_one hM a hX)).2
  linarith

/-- Decomposition of the count of integers in `[1, X]` falling into a finite set `G` of residue
classes modulo `M` as a sum over `a ∈ G`. -/
theorem card_filter_zmod_mem_eq_sum (M : ℕ) (G : Finset (ZMod M)) (X : ℝ) :
    ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) ∈ G).card =
      ∑ a ∈ G, residueCountInIcc M a X := by
  have hunion :
      ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) ∈ G) =
        G.biUnion fun a ↦ (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) = a := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hn, hG⟩
      exact ⟨(n : ZMod M), hG, hn, rfl⟩
    · rintro ⟨a, haG, hn, rfl⟩
      exact ⟨hn, haG⟩
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [residueCountInIcc_def]
  · intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left]
    intro n hna hnb
    simp only [Finset.mem_filter] at hna hnb
    exact hab (hna.2.symm.trans hnb.2)

/-- Counting error bound for integers in `[1, X]` falling into a set `G` of residue classes
modulo `M > 0`. -/
theorem abs_card_filter_zmod_mem_sub_le {M : ℕ} (hM : 0 < M) (G : Finset (ZMod M))
    {X : ℝ} (hX : 0 ≤ X) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦ (n : ZMod M) ∈ G).card : ℝ) -
        (G.card : ℝ) * (X / (M : ℝ))| ≤ (G.card : ℝ) := by
  rw [card_filter_zmod_mem_eq_sum, Nat.cast_sum]
  have hconst : (G.card : ℝ) * (X / (M : ℝ)) = ∑ _a ∈ G, (X / (M : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_sub_distrib]
  calc |∑ a ∈ G, ((residueCountInIcc M a X : ℝ) - X / (M : ℝ))|
      ≤ ∑ a ∈ G, |(residueCountInIcc M a X : ℝ) - X / (M : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ G, (1 : ℝ) :=
      Finset.sum_le_sum fun a _ ↦ abs_residueCountInIcc_sub_div_le_one hM a hX
    _ = (G.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

end ResidueCounting

/-! ### Concrete Walk Examples and Miller et al.'s Explicit Decimal Dead End -/

section ConcreteExamples

private theorem not_squarefree_of_sq_dvd {p m : ℕ} (hp : 1 < p) (hdvd : p * p ∣ m) :
    ¬ Squarefree m := fun h ↦ by
  have hu := h p hdvd
  rw [Nat.isUnit_iff] at hu
  omega

private theorem squarefree_mul_prime {n p : ℕ} (hn : Squarefree n) (hp : p.Prime)
    (hcop : n.Coprime p) : Squarefree (n * p) :=
  Nat.squarefree_mul_iff.mpr ⟨hcop, hn, hp.squarefree⟩

/-- Appending `6` to `5` gives `56 = 2^3 * 7`, which is not square-free. -/
theorem not_squarefree_fiftySix : ¬ Squarefree (10 * 5 + 6) :=
  not_squarefree_of_sq_dvd (p := 2) (by decide) ⟨14, by norm_num⟩

/-- Appending `1` to `5` gives `51 = 3 * 17`, which is square-free. -/
theorem squarefree_fiftyOne : Squarefree (10 * 5 + 1) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  exact squarefree_mul_prime h3.squarefree h17 (by decide)

/-- Appending `3` to `51` gives `513 = 3^3 * 19`, which is not square-free. -/
theorem not_squarefree_fiveHundredThirteen : ¬ Squarefree (10 * 51 + 3) :=
  not_squarefree_of_sq_dvd (p := 3) (by decide) ⟨57, by norm_num⟩

/-- Appending `9` to `51` gives `519 = 3 * 173`, which is square-free. -/
theorem squarefree_fiveHundredNineteen : Squarefree (10 * 51 + 9) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h173 : Nat.Prime 173 := by norm_num
  exact squarefree_mul_prime h3.squarefree h173 (by decide)

/-- Structural-recursion binary exponentiation modulo `m` with recursion depth `k`. -/
private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else
      let half := powModAux a m k (e / 2)
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private theorem zmod_pow_eq_powModAux (a m : ℕ) :
    ∀ k e : ℕ, e < 2 ^ k → (a : ZMod m) ^ e = (powModAux a m k e : ZMod m)
  | 0, e, he => by
    have he0 : e = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst he0
    simp [powModAux, ZMod.natCast_mod]
  | k + 1, e, he => by
    unfold powModAux
    split_ifs with he0 heven
    · subst he0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ k := by
        rw [pow_succ'] at he
        omega
      have ih := zmod_pow_eq_powModAux a m k (e / 2) hlt
      have heeq : e = e / 2 + e / 2 := by omega
      conv_lhs => rw [heeq, pow_add, ih]
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ k := by
        rw [pow_succ'] at he
        omega
      have ih := zmod_pow_eq_powModAux a m k (e / 2) hlt
      have heeq : e = e / 2 + e / 2 + 1 := by omega
      conv_lhs => rw [heeq, pow_add, pow_add, pow_one, ih]
      simp [ZMod.natCast_mod]

private theorem zmod_pow_eq_one_of_powModAux {a e m k : ℕ}
    (hk : e < 2 ^ k) (h : powModAux a m k e = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [zmod_pow_eq_powModAux a m k e hk, h, Nat.cast_one]

private theorem zmod_pow_ne_one_of_powModAux {a e m k : ℕ} (hm : 1 < m)
    (hk : e < 2 ^ k) (h1 : powModAux a m k e ≠ 1) (h2 : powModAux a m k e < m) :
    (a : ZMod m) ^ e ≠ 1 := by
  rw [zmod_pow_eq_powModAux a m k e hk]
  intro heq
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2, ZMod.val_one] at hv
  exact h1 hv

private theorem prime_102811 : Nat.Prime 102811 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have h149 : Nat.Prime 149 := by norm_num
  refine lucas_primality 102811 (2 : ZMod 102811)
    (zmod_pow_eq_one_of_powModAux (k := 18) (by decide) (by decide)) ?_
  intro q hq hqdvd
  have hfac : 102811 - 1 = 2 * 3 * 5 * 23 * 149 := by norm_num
  rw [hfac] at hqdvd
  have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 23 ∨ q = 149 := by
    rcases hq.dvd_mul.mp hqdvd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq h2).mp h)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h3).mp h))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h5).mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h23).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h149).mp h))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    exact zmod_pow_ne_one_of_powModAux (k := 18) (by decide) (by decide) (by decide) (by decide)

private theorem prime_386158117 : Nat.Prime 386158117 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h313 : Nat.Prime 313 := by norm_num
  refine lucas_primality 386158117 (2 : ZMod 386158117)
    (zmod_pow_eq_one_of_powModAux (k := 30) (by decide) (by decide)) ?_
  intro q hq hqdvd
  have hfac : 386158117 - 1 = 2 ^ 2 * 3 * 313 * 102811 := by norm_num
  rw [hfac] at hqdvd
  have hcases : q = 2 ∨ q = 3 ∨ q = 313 ∨ q = 102811 := by
    rcases hq.dvd_mul.mp hqdvd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq h2).mp (hq.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h3).mp h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h313).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_102811).mp h)))
  rcases hcases with rfl | rfl | rfl | rfl <;>
    exact zmod_pow_ne_one_of_powModAux (k := 30) (by decide) (by decide) (by decide) (by decide)

private theorem prime_6950846107 : Nat.Prime 6950846107 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  refine lucas_primality 6950846107 (2 : ZMod 6950846107)
    (zmod_pow_eq_one_of_powModAux (k := 34) (by decide) (by decide)) ?_
  intro q hq hqdvd
  have hfac : 6950846107 - 1 = 2 * 3 ^ 2 * 386158117 := by norm_num
  rw [hfac] at hqdvd
  have hcases : q = 2 ∨ q = 3 ∨ q = 386158117 := by
    rcases hq.dvd_mul.mp hqdvd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq h2).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h3).mp (hq.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_386158117).mp h))
  rcases hcases with rfl | rfl | rfl <;>
    exact zmod_pow_ne_one_of_powModAux (k := 34) (by decide) (by decide) (by decide) (by decide)

private theorem prime_35363 : Nat.Prime 35363 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h17681 : Nat.Prime 17681 := by norm_num
  refine lucas_primality 35363 (2 : ZMod 35363)
    (zmod_pow_eq_one_of_powModAux (k := 17) (by decide) (by decide)) ?_
  intro q hq hqdvd
  have hfac : 35363 - 1 = 2 * 17681 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq h2).mp h; subst this
    exact zmod_pow_ne_one_of_powModAux (k := 17) (by decide) (by decide) (by decide) (by decide)
  · have := (Nat.prime_dvd_prime_iff_eq hq h17681).mp h; subst this
    exact zmod_pow_ne_one_of_powModAux (k := 17) (by decide) (by decide) (by decide) (by decide)

/-- Miller et al.'s explicit decimal square-free dead end `N = 231546210170694222`. -/
theorem isSquarefreeDeadEnd_ten_millerExample :
    Nat.IsSquarefreeDeadEnd 10 231546210170694222 := by
  rw [Nat.isSquarefreeDeadEnd_iff]
  constructor
  · have h2 : Nat.Prime 2 := by norm_num
    have h3 : Nat.Prime 3 := by norm_num
    have h157 : Nat.Prime 157 := by norm_num
    have hsq : Squarefree (2 * 3 * 157 * 35363 * 6950846107) := by
      have s1 : Squarefree (2 * 3) := squarefree_mul_prime h2.squarefree h3 (by decide)
      have s2 : Squarefree (2 * 3 * 157) := squarefree_mul_prime s1 h157 (by decide)
      have s3 : Squarefree (2 * 3 * 157 * 35363) :=
        squarefree_mul_prime s2 prime_35363 (by decide)
      exact squarefree_mul_prime s3 prime_6950846107 (by decide)
    have hfac : 2 * 3 * 157 * 35363 * 6950846107 = 231546210170694222 := by norm_num
    rwa [hfac] at hsq
  · intro d hd
    interval_cases d
    · exact not_squarefree_of_sq_dvd (p := 2) (by decide) ⟨578865525426735555, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 11) (by decide) ⟨19136050427330101, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 19) (by decide) ⟨6414022442401502, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 7) (by decide) ⟨47254328606264127, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 2) (by decide) ⟨578865525426735556, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 5) (by decide) ⟨92618484068277689, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 3) (by decide) ⟨257273566856326914, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 13) (by decide) ⟨13700959181697883, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 2) (by decide) ⟨578865525426735557, by norm_num⟩
    · exact not_squarefree_of_sq_dvd (p := 17) (by decide) ⟨8011979590681461, by norm_num⟩

/-- Non-vacuity of the decimal dead-end counting function at Miller et al.'s example. -/
theorem one_le_decimalDeadEndCount_millerExample :
    1 ≤ decimalDeadEndCount (231546210170694222 : ℝ) := by
  rw [decimalDeadEndCount, deadEndCount_def]
  have hmem :
      231546210170694222 ∈
        (Finset.Icc 1 ⌊(231546210170694222 : ℝ)⌋₊).filter (Nat.IsSquarefreeDeadEnd 10) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hfl : ⌊(231546210170694222 : ℝ)⌋₊ = 231546210170694222 := by
      simp
    rw [hfl]
    exact ⟨⟨by omega, le_rfl⟩, isSquarefreeDeadEnd_ten_millerExample⟩
  exact Finset.card_pos.mpr ⟨231546210170694222, hmem⟩

end ConcreteExamples

end Papers.arxiv_2602_05095
