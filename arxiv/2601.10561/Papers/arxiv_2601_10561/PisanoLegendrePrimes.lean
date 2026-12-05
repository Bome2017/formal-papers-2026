module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Andoyo, "(a,b)-Fibonacci-Legendre
   Cordial Graphs and k-Pisano-Legendre Primes", arXiv:2601.10561,
   https://arxiv.org/abs/2601.10561, DOI: https://doi.org/10.62072/acm.2026.09011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2601_10561.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Properties, Distribution, Conjectures, and Open Questions on `k`-Pisano-Legendre Primes

This module formalizes Sections 4 and 5 of J. D. Andoyo, *`(a,b)`-Fibonacci-Legendre Cordial
Graphs and `k`-Pisano-Legendre Primes* (`arXiv:2601.10561v1`), under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers:

- Cardinality and parity formulas for the Legendre residue-index sets $\Lambda_j^p(a, b)$ of a
  $k$-Pisano-Legendre prime, together with evenness of every $k \in \chi(0, 1)$.
- Exact evaluation of $|\Lambda_0^p(0, 1)| = \pi_p(0, 1) / z(p) \in \{1, 2, 4\}$ via the
  Fibonacci order of apparition `Nat.fibApparition`, characterization of $|\Lambda_0^p(0, 1)| = 4$
  by oddness of $z(p)$, and resulting characterizations of $k$-Pisano-Legendre primes relative to
  $(0, 1)$ (including the concrete witness $p = 5$, $k = -4$).
- The prime fiber $\vartheta_{(a, b)}(k)$ (`pisanoLegendrePrimes`), the least $k$-Pisano-Legendre
  prime $\zeta_{(a, b)}(k)$ (`leastPisanoLegendrePrime`) with exact evaluations at benchmark
  entries, the bounded prime set $\varpi_{(a, b)}^n(k)$ (`pisanoLegendrePrimesUpTo`), the prime
  counting function $\omega_{(a, b)}^n(k)$ (`pisanoLegendrePrimeCount`), and its monotone limit
  $\lim_{n \to \infty} \omega_{(a, b)}^n(k) = |\vartheta_{(a, b)}(k)|$ in `ℕ∞`.
- Statement-level `Prop` definitions for the three conjectures in Section 4 and the five open
  questions in Section 5, the classical Fibonacci equivalence for
  $|\vartheta_{(0, 1)}(0)| = \aleph_0$, and index-shift invariance `(a, b) ↦ (b, a + b)` resolving
  the set-equality questions affirmatively.

## Main declarations

- `Papers.arxiv_2601_10561.card_pisanoLegendreSet_one_rat`, `even_iff_even_pisanoHoradam`,
  `even_of_mem_pisanoSet_zero_one`, `isPisanoLegendrePrime_iff_card_neg_one_rat`,
  `isPisanoLegendrePrime_iff_card_zero_rat`, `isPisanoLegendrePrime_iff_card_neg_one_or_zero_rat`.
- `Papers.arxiv_2601_10561.pisanoLegendreSet_zero_one_zero_eq`, `card_pisanoLegendreSet_zero_fib`,
  `card_pisanoLegendreSet_zero_fib_rat`, `card_pisanoLegendreSet_zero_fib_mem`,
  `card_pisanoLegendreSet_zero_fib_eq_four_iff`,
  `isPisanoLegendrePrime_zero_one_iff_of_odd_fibApparition`, `isPisanoLegendrePrime_zero_one_five`,
  `exists_mem_card_neg_one_of_isPisanoLegendrePrime_zero_one`,
  `counterexample_isPisanoLegendrePrime_zero_one_unlinked`,
  `isPisanoLegendrePrime_zero_one_iff_exists_card_zero`.
- `Papers.arxiv_2601_10561.pisanoLegendrePrimes`, `leastPisanoLegendrePrime`,
  `pisanoLegendrePrimesUpTo`, `pisanoLegendrePrimeCount`, `tendsto_pisanoLegendrePrimeCount`.
- `Papers.arxiv_2601_10561.QuadraticLowerBoundConjecture`, `InfinitePisanoSetConjecture`,
  `InfiniteZeroPisanoLegendrePrimesConjecture`,
  `infinite_unlinked_of_card_pisanoLegendrePrimes_zero_eq_aleph0`,
  `counterexample_pisanoLegendrePrimes_zero_unlinked_set`,
  `card_pisanoLegendrePrimes_zero_eq_aleph0_iff`,
  `card_pisanoLegendrePrimes_zero_eq_aleph0_iff_exists_mem`.
- `Papers.arxiv_2601_10561.ConstantRangeQuestion`, `AllPisanoLegendreFibersInfiniteQuestion`,
  `EqualPisanoSetsQuestion`, `EqualPisanoLegendrePrimeSetsQuestion`,
  `EqualBoundedPisanoLegendrePrimeSetsQuestion`, `isPisanoLegendrePrime_shift`, `pisanoSet_shift`,
  `pisanoLegendrePrimes_shift`, `equalPisanoSetsQuestion_holds`,
  `equalPisanoLegendrePrimeSetsQuestion_holds`, `equalBoundedPisanoLegendrePrimeSetsQuestion_holds`.

## Source correspondence

Source: `_a,b_-Fibonacci-Legendre_Cordial_Graphs.tex`
(`arXiv:2601.10561v1`).
- Section 4, Proposition 4.1 `\label{pro1}` (L927–938): `card_pisanoLegendreSet_one_rat`.
- Section 4, Corollary 4.1 (L940–946): `even_iff_even_pisanoHoradam`,
  `even_of_mem_pisanoSet_zero_one`.
- Section 4, Corollary 4.2 `\label{cor1}` (L948–955):
  `isPisanoLegendrePrime_iff_card_neg_one_rat`, `isPisanoLegendrePrime_iff_card_zero_rat`,
  `isPisanoLegendrePrime_iff_card_neg_one_or_zero_rat`.
- Section 4, Proposition 4.2 `\label{pro2}` (L958–966): `pisanoLegendreSet_zero_one_zero_eq`,
  `card_pisanoLegendreSet_zero_fib`, `card_pisanoLegendreSet_zero_fib_rat`,
  `card_pisanoLegendreSet_zero_fib_mem`, `card_pisanoLegendreSet_zero_fib_eq_four_iff`.
- Section 4, Corollaries 4.3 `\label{cor2}` & 4.4 `\label{cor3}` (L969–978):
  `isPisanoLegendrePrime_zero_one_iff_of_odd_fibApparition`, `isPisanoLegendrePrime_zero_one_five`,
  `exists_mem_card_neg_one_of_isPisanoLegendrePrime_zero_one`,
  `counterexample_isPisanoLegendrePrime_zero_one_unlinked`,
  `isPisanoLegendrePrime_zero_one_iff_exists_card_zero`.
- Section 4, Table 2 `\label{tab2}` and $\zeta_{(a, b)}$, $\vartheta_{(a, b)}$,
  $\varpi_{(a, b)}^n$, $\omega_{(a, b)}^n$ (L980–1104): `pisanoLegendrePrimes`,
  `leastPisanoLegendrePrime`, `leastPisanoLegendrePrime_zero_one_neg_two`,
  `isPisanoLegendrePrime_zero_one_seven`, `leastPisanoLegendrePrime_zero_one_neg_four`,
  `leastPisanoLegendrePrime_zero_one_zero`, `leastPisanoLegendrePrime_two_one_zero`,
  `pisanoLegendrePrimesUpTo`, `pisanoLegendrePrimeCount`, `monotone_pisanoLegendrePrimeCount`,
  `tendsto_pisanoLegendrePrimeCount`.
- Section 4, Conjectures 4.1 (L1021–1025), 4.2 `\label{con1}` (L1033–1036), 4.3 `\label{con3}`
  (L1115–1117), and Corollary 4.5 (L1120–1122): `QuadraticLowerBoundConjecture`,
  `InfinitePisanoSetConjecture`, `InfiniteZeroPisanoLegendrePrimesConjecture`,
  `infinite_unlinked_of_card_pisanoLegendrePrimes_zero_eq_aleph0`,
  `counterexample_pisanoLegendrePrimes_zero_unlinked_set`,
  `card_pisanoLegendrePrimes_zero_eq_aleph0_iff`,
  `card_pisanoLegendrePrimes_zero_eq_aleph0_iff_exists_mem`.
- Section 5, Questions 5.1–5.5 (L1149–1169): `ConstantRangeQuestion`,
  `AllPisanoLegendreFibersInfiniteQuestion`, `EqualPisanoSetsQuestion`,
  `EqualPisanoLegendrePrimeSetsQuestion`, `EqualBoundedPisanoLegendrePrimeSetsQuestion`,
  `pisanoSet_shift`, `pisanoLegendrePrimes_shift`, `equalPisanoSetsQuestion_holds`,
  `equalPisanoLegendrePrimeSetsQuestion_holds`,
  `equalBoundedPisanoLegendrePrimeSetsQuestion_holds`.
-/

public section

namespace Papers.arxiv_2601_10561

/-! ### 1. Cardinality and Parity Formulas for `k`-Pisano-Legendre Primes -/

/-- For any `k`-Pisano-Legendre prime `p` relative to `(a, b)`, the positive-residue index count
satisfies $|\Lambda_1^p(a, b)| = (\pi_p(a, b) + k) / 2$ over `ℚ`. -/
theorem card_pisanoLegendreSet_one_rat {a b : ℤ} {p : ℕ} [Fact p.Prime] {k : ℤ}
    (h : IsPisanoLegendrePrime a b p k) :
    ((pisanoLegendreSet a b p 1).card : ℚ) =
      ((Int.pisanoHoradam a b p : ℚ) + (k : ℚ)) / 2 := by
  have htwo : 2 * ((pisanoLegendreSet a b p 1).card : ℚ) =
      (Int.pisanoHoradam a b p : ℚ) + (k : ℚ) := by
    exact_mod_cast two_mul_card_pisanoLegendreSet_one h
  linarith

/-- If `p` is a `k`-Pisano-Legendre prime relative to `(a, b)`, then `k` and the `(a, b)`-Pisano
period $\pi_p(a, b)$ have the same parity. -/
theorem even_iff_even_pisanoHoradam {a b : ℤ} {p : ℕ} {k : ℤ} (h : IsPisanoLegendrePrime a b p k) :
    Even k ↔ Even (Int.pisanoHoradam a b p : ℤ) := by
  have : Fact p.Prime := ⟨h.prime⟩
  have htwo := two_mul_card_pisanoLegendreSet_one h
  rw [Int.even_iff, Int.even_iff]
  omega

/-- Every integer `k` in the classical Fibonacci Pisano set $\chi(0, 1)$ is even. -/
theorem even_of_mem_pisanoSet_zero_one : ∀ k ∈ pisanoSet 0 1, Even k := by
  intro k hk
  rw [mem_pisanoSet_iff] at hk
  rcases hk with ⟨p, hp⟩
  rw [even_iff_even_pisanoHoradam hp, Int.pisanoHoradam_zero_one_eq_pisanoFib, Int.even_natCast]
  exact Nat.even_pisanoFib hp.three_le

/-- An odd prime `p` is a `k`-Pisano-Legendre prime relative to `(a, b)` if and only if
$|\Lambda_{-1}^p(a, b)| = (\pi_p(a, b) - k - 2 |\Lambda_0^p(a, b)|) / 2$. -/
theorem isPisanoLegendrePrime_iff_card_neg_one_rat {a b : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : ℤ) :
    IsPisanoLegendrePrime a b p k ↔
      ((pisanoLegendreSet a b p (-1)).card : ℚ) =
        ((Int.pisanoHoradam a b p : ℚ) - (k : ℚ) -
          2 * ((pisanoLegendreSet a b p 0).card : ℚ)) / 2 := by
  have hsum :
      ((pisanoLegendreSet a b p 1).card : ℚ) + ((pisanoLegendreSet a b p 0).card : ℚ) +
          ((pisanoLegendreSet a b p (-1)).card : ℚ) =
        (Int.pisanoHoradam a b p : ℚ) := by
    exact_mod_cast card_pisanoLegendreSet_sum a b p
  rw [isPisanoLegendrePrime_iff_of_prime, pisanoLegendreIndex_apply]
  refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun hq ↦ ⟨hp2, ?_⟩⟩
  · have hk' :
        ((pisanoLegendreSet a b p 1).card : ℚ) - ((pisanoLegendreSet a b p (-1)).card : ℚ) -
            ((pisanoLegendreSet a b p 0).card : ℚ) = (k : ℚ) := by
      exact_mod_cast hk
    linarith
  · have hk' :
        ((pisanoLegendreSet a b p 1).card : ℚ) - ((pisanoLegendreSet a b p (-1)).card : ℚ) -
            ((pisanoLegendreSet a b p 0).card : ℚ) = (k : ℚ) := by
      linarith
    exact_mod_cast hk'

/-- An odd prime `p` is a `k`-Pisano-Legendre prime relative to `(a, b)` if and only if
$|\Lambda_0^p(a, b)| = (\pi_p(a, b) - k - 2 |\Lambda_{-1}^p(a, b)|) / 2$. -/
theorem isPisanoLegendrePrime_iff_card_zero_rat {a b : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : ℤ) :
    IsPisanoLegendrePrime a b p k ↔
      ((pisanoLegendreSet a b p 0).card : ℚ) =
        ((Int.pisanoHoradam a b p : ℚ) - (k : ℚ) -
          2 * ((pisanoLegendreSet a b p (-1)).card : ℚ)) / 2 := by
  rw [isPisanoLegendrePrime_iff_card_neg_one_rat hp2 k]
  constructor <;> intro h <;> linarith

/-- Disjunctive form of the rational cardinality characterization of `k`-Pisano-Legendre primes
for an odd prime `p`. -/
theorem isPisanoLegendrePrime_iff_card_neg_one_or_zero_rat {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (k : ℤ) :
    IsPisanoLegendrePrime a b p k ↔
      ((pisanoLegendreSet a b p (-1)).card : ℚ) =
          ((Int.pisanoHoradam a b p : ℚ) - (k : ℚ) -
            2 * ((pisanoLegendreSet a b p 0).card : ℚ)) / 2 ∨
        ((pisanoLegendreSet a b p 0).card : ℚ) =
          ((Int.pisanoHoradam a b p : ℚ) - (k : ℚ) -
            2 * ((pisanoLegendreSet a b p (-1)).card : ℚ)) / 2 := by
  refine ⟨fun h ↦ Or.inl ((isPisanoLegendrePrime_iff_card_neg_one_rat hp2 k).mp h), fun h ↦ ?_⟩
  rcases h with h | h
  · exact (isPisanoLegendrePrime_iff_card_neg_one_rat hp2 k).mpr h
  · exact (isPisanoLegendrePrime_iff_card_zero_rat hp2 k).mpr h

/-! ### 2. Classical Fibonacci Order of Apparition and Zero-Residue Counts -/

/-- For any prime `p`, the zero-residue index set $\Lambda_0^p(0, 1)$ consists of all indices
`ξ < Nat.pisanoFib p` whose Fibonacci number `Nat.fib ξ` is divisible by `p`. -/
theorem pisanoLegendreSet_zero_one_zero_eq (p : ℕ) [Fact p.Prime] :
    pisanoLegendreSet 0 1 p 0 =
      (Finset.range (Nat.pisanoFib p)).filter (fun ξ ↦ p ∣ Nat.fib ξ) := by
  ext ξ
  simp only [mem_pisanoLegendreSet_iff, Int.pisanoHoradam_zero_one_eq_pisanoFib,
    abFib_zero_one_eq_natCast_fib, Finset.mem_filter, Finset.mem_range,
    legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_eq_zero_iff]

/-- For any prime `p`, $|\Lambda_0^p(0, 1)| = \pi_p(0, 1) / z(p)$ in `ℕ`. -/
theorem card_pisanoLegendreSet_zero_fib (p : ℕ) [Fact p.Prime] :
    (pisanoLegendreSet 0 1 p 0).card = Nat.pisanoFib p / Nat.fibApparition p := by
  rw [pisanoLegendreSet_zero_one_zero_eq]
  exact Nat.card_filter_dvd_pisanoFib (Fact.out : p.Prime).pos

/-- Rational division form $|\Lambda_0^p(0, 1)| = \pi_p(0, 1) / z(p)$ over `ℚ` for any prime `p`. -/
theorem card_pisanoLegendreSet_zero_fib_rat (p : ℕ) [Fact p.Prime] :
    ((pisanoLegendreSet 0 1 p 0).card : ℚ) =
      (Int.pisanoHoradam 0 1 p : ℚ) / (Nat.fibApparition p : ℚ) := by
  rw [card_pisanoLegendreSet_zero_fib, Int.pisanoHoradam_zero_one_eq_pisanoFib]
  have hdvd : Nat.fibApparition p ∣ Nat.pisanoFib p := Nat.fibApparition_dvd_pisanoFib p
  have hpos : 0 < Nat.fibApparition p := Nat.fibApparition_pos (Fact.out : p.Prime).pos
  have hne : (Nat.fibApparition p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [Nat.cast_div hdvd hne]

/-- For every odd prime `p`, $|\Lambda_0^p(0, 1)| \in \{1, 2, 4\}$. -/
theorem card_pisanoLegendreSet_zero_fib_mem {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (pisanoLegendreSet 0 1 p 0).card ∈ ({1, 2, 4} : Set ℕ) := by
  have hp_ge := (Fact.out : p.Prime).two_le
  rw [card_pisanoLegendreSet_zero_fib]
  exact Nat.pisanoFib_div_fibApparition_mem (by omega)

/-- For every odd prime `p`, $|\Lambda_0^p(0, 1)| = 4$ holds if and only if the Fibonacci order of
apparition `Nat.fibApparition p` is odd. -/
theorem card_pisanoLegendreSet_zero_fib_eq_four_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (pisanoLegendreSet 0 1 p 0).card = 4 ↔ Odd (Nat.fibApparition p) := by
  have hp_ge := (Fact.out : p.Prime).two_le
  rw [card_pisanoLegendreSet_zero_fib]
  exact Nat.pisanoFib_div_fibApparition_eq_four_iff (by omega)

/-- If `p` is an odd prime with odd Fibonacci order of apparition $z(p)$, then `p` is a
`k`-Pisano-Legendre prime relative to `(0, 1)` if and only if
$|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - k) / 2 - 4$. -/
theorem isPisanoLegendrePrime_zero_one_iff_of_odd_fibApparition {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hodd : Odd (Nat.fibApparition p)) (k : ℤ) :
    IsPisanoLegendrePrime 0 1 p k ↔
      ((pisanoLegendreSet 0 1 p (-1)).card : ℚ) =
        ((Int.pisanoHoradam 0 1 p : ℚ) - (k : ℚ)) / 2 - 4 := by
  rw [isPisanoLegendrePrime_iff_card_neg_one_rat hp2 k,
    (card_pisanoLegendreSet_zero_fib_eq_four_iff hp2).mpr hodd]
  push_cast
  constructor <;> intro h <;> linarith

/-- Concrete witness at `p = 5`: the Fibonacci order of apparition $z(5) = 5$ is odd and `5` is a
`(-4)`-Pisano-Legendre prime relative to `(0, 1)`. -/
theorem isPisanoLegendrePrime_zero_one_five :
    Odd (Nat.fibApparition 5) ∧ IsPisanoLegendrePrime 0 1 5 (-4) := by
  refine ⟨by rw [Nat.fibApparition_five]; exact ⟨2, rfl⟩, ?_⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hpi : Int.pisanoHoradam 0 1 5 = 20 := by
    rw [Int.pisanoHoradam_zero_one_eq_pisanoFib]; exact Nat.pisanoFib_five
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  rw [pisanoLegendreIndex_apply]
  simp only [pisanoLegendreSet_eq, hpi, abFib_zero_one_eq_natCast_fib]
  decide +revert

/-- Forward implication for classical Fibonacci `k`-Pisano-Legendre primes: if an odd prime `p` is
a `k`-Pisano-Legendre prime relative to `(0, 1)`, then there exists $\epsilon \in \{1, 2, 4\}$
such that $|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - k - 2\epsilon) / 2$. -/
theorem exists_mem_card_neg_one_of_isPisanoLegendrePrime_zero_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {k : ℤ} (h : IsPisanoLegendrePrime 0 1 p k) :
    ∃ ε ∈ ({1, 2, 4} : Set ℕ),
      ((pisanoLegendreSet 0 1 p (-1)).card : ℚ) =
        ((Int.pisanoHoradam 0 1 p : ℚ) - (k : ℚ) - 2 * (ε : ℚ)) / 2 :=
  ⟨(pisanoLegendreSet 0 1 p 0).card, card_pisanoLegendreSet_zero_fib_mem hp2,
    (isPisanoLegendrePrime_iff_card_neg_one_rat hp2 k).mp h⟩

/-- Counterexample to the unlinked converse at `p = 3` and `k = 0`: choosing $\epsilon = 1 \in
\{1, 2, 4\}$ satisfies $|\Lambda_{-1}^3(0, 1)| = (\pi_3(0, 1) - 0 - 2\epsilon) / 2 = 3$, whereas
`3` is not a `0`-Pisano-Legendre prime relative to `(0, 1)`. -/
theorem counterexample_isPisanoLegendrePrime_zero_one_unlinked :
    (∃ ε ∈ ({1, 2, 4} : Set ℕ),
      ((@pisanoLegendreSet 0 1 3 ⟨Nat.prime_three⟩ (-1)).card : ℚ) =
        ((Int.pisanoHoradam 0 1 3 : ℚ) - 0 - 2 * (ε : ℚ)) / 2) ∧
      ¬ IsPisanoLegendrePrime 0 1 3 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpi : Int.pisanoHoradam 0 1 3 = 8 := by
    rw [Int.pisanoHoradam_zero_one_eq_pisanoFib]; exact Nat.pisanoFib_three
  have hcard : (pisanoLegendreSet 0 1 3 (-1)).card = 3 := by
    simp only [pisanoLegendreSet_eq, hpi, abFib_zero_one_eq_natCast_fib]; decide +revert
  refine ⟨⟨1, by simp, by rw [hcard, hpi]; norm_num⟩, fun h0 ↦ ?_⟩
  have huniq := h0.unique isPisanoLegendrePrime_zero_one_three
  omega

/-- Repaired biconditional for classical Fibonacci `k`-Pisano-Legendre primes: an odd prime `p` is
a `k`-Pisano-Legendre prime relative to `(0, 1)` if and only if there exists
$\epsilon \in \{1, 2, 4\}$ with $\epsilon = |\Lambda_0^p(0, 1)|$ and
$|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - k - 2\epsilon) / 2$. -/
theorem isPisanoLegendrePrime_zero_one_iff_exists_card_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : ℤ) :
    IsPisanoLegendrePrime 0 1 p k ↔
      ∃ ε ∈ ({1, 2, 4} : Set ℕ),
        ε = (pisanoLegendreSet 0 1 p 0).card ∧
          ((pisanoLegendreSet 0 1 p (-1)).card : ℚ) =
            ((Int.pisanoHoradam 0 1 p : ℚ) - (k : ℚ) - 2 * (ε : ℚ)) / 2 := by
  refine ⟨fun h ↦ ⟨(pisanoLegendreSet 0 1 p 0).card, card_pisanoLegendreSet_zero_fib_mem hp2, rfl,
    (isPisanoLegendrePrime_iff_card_neg_one_rat hp2 k).mp h⟩, ?_⟩
  rintro ⟨ε, _, rfl, hq⟩
  exact (isPisanoLegendrePrime_iff_card_neg_one_rat hp2 k).mpr hq

/-! ### 3. Prime Fibers, Least `k`-PL Primes, Benchmark Values, and Asymptotic Counting -/

/-- The set $\vartheta_{(a, b)}(k)$ of all `k`-Pisano-Legendre primes relative to `(a, b)`. -/
def pisanoLegendrePrimes (a b : ℤ) (k : ℤ) : Set ℕ := {p : ℕ | IsPisanoLegendrePrime a b p k}

theorem pisanoLegendrePrimes_def (a b : ℤ) (k : ℤ) :
    pisanoLegendrePrimes a b k = {p : ℕ | IsPisanoLegendrePrime a b p k} := by rfl

@[simp] theorem mem_pisanoLegendrePrimes_iff {a b : ℤ} {k : ℤ} {p : ℕ} :
    p ∈ pisanoLegendrePrimes a b k ↔ IsPisanoLegendrePrime a b p k := by rfl

@[simp] theorem nonempty_pisanoLegendrePrimes_iff {a b k : ℤ} :
    (pisanoLegendrePrimes a b k).Nonempty ↔ k ∈ pisanoSet a b := by simp [Set.Nonempty]

/-- The least `k`-Pisano-Legendre prime $\zeta_{(a, b)}(k) = \min \vartheta_{(a, b)}(k)$ relative
to `(a, b)` (defaulting to `0` when $\vartheta_{(a, b)}(k)$ is empty). -/
noncomputable def leastPisanoLegendrePrime (a b : ℤ) (k : ℤ) : ℕ :=
  sInf (pisanoLegendrePrimes a b k)

theorem leastPisanoLegendrePrime_def (a b : ℤ) (k : ℤ) :
    leastPisanoLegendrePrime a b k = sInf (pisanoLegendrePrimes a b k) := by rfl

/-- Whenever $k \in \chi(a, b)$, `leastPisanoLegendrePrime a b k` is itself a
`k`-Pisano-Legendre prime relative to `(a, b)`. -/
theorem leastPisanoLegendrePrime_spec {a b k : ℤ} (hk : k ∈ pisanoSet a b) :
    IsPisanoLegendrePrime a b (leastPisanoLegendrePrime a b k) k := by
  rw [leastPisanoLegendrePrime_def, ← mem_pisanoLegendrePrimes_iff]
  exact Nat.sInf_mem (nonempty_pisanoLegendrePrimes_iff.mpr hk)

/-- `leastPisanoLegendrePrime a b k` is less than or equal to every `k`-Pisano-Legendre prime
relative to `(a, b)`. -/
theorem leastPisanoLegendrePrime_le {a b k : ℤ} {p : ℕ} (hp : IsPisanoLegendrePrime a b p k) :
    leastPisanoLegendrePrime a b k ≤ p := by
  rw [leastPisanoLegendrePrime_def]
  exact Nat.sInf_le (mem_pisanoLegendrePrimes_iff.mpr hp)

private lemma leastPisanoLegendrePrime_eq_of_forall_lt {a b k : ℤ} {p : ℕ}
    (hp : IsPisanoLegendrePrime a b p k) (hmin : ∀ q < p, ¬ IsPisanoLegendrePrime a b q k) :
    leastPisanoLegendrePrime a b k = p := by
  refine le_antisymm (leastPisanoLegendrePrime_le hp) ?_
  by_contra hlt
  push Not at hlt
  exact hmin _ hlt (leastPisanoLegendrePrime_spec hp.mem_pisanoSet)

/-- Exact evaluation $\zeta_{(0, 1)}(-2) = 3$ over all odd primes. -/
theorem leastPisanoLegendrePrime_zero_one_neg_two : leastPisanoLegendrePrime 0 1 (-2) = 3 := by
  refine leastPisanoLegendrePrime_eq_of_forall_lt isPisanoLegendrePrime_zero_one_three
    fun q _ hp ↦ ?_
  have h3 := hp.three_le
  omega

private lemma pisanoHoradam_zero_one_seven : Int.pisanoHoradam 0 1 7 = 16 := by
  have hdvd : Int.pisanoHoradam 0 1 7 ∣ 16 := by
    rw [Int.pisanoHoradam_dvd_iff_periodic 0 1 (by decide : 0 < 7), Int.periodic_zmod_horadam_iff]
    decide
  have hpos : 0 < Int.pisanoHoradam 0 1 7 := Int.pisanoHoradam_pos 0 1 (by decide)
  have hle : Int.pisanoHoradam 0 1 7 ≤ 16 := Nat.le_of_dvd (by decide) hdvd
  by_contra hne
  have hlt : Int.pisanoHoradam 0 1 7 < 16 := lt_of_le_of_ne hle hne
  have hper : ((abFib 0 1 (Int.pisanoHoradam 0 1 7) : ℤ) : ZMod 7) = (0 : ZMod 7) ∧
      ((abFib 0 1 (Int.pisanoHoradam 0 1 7 + 1) : ℤ) : ZMod 7) = (1 : ZMod 7) :=
    (Int.periodic_zmod_horadam_iff 0 1).mp (Int.periodic_zmod_horadam_pisanoHoradam 0 1 7)
  set m := Int.pisanoHoradam 0 1 7
  have hm : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 := by interval_cases m <;> simp_all
  rcases hm with h | h | h | h <;> (rw [h] at hper; revert hper; decide)

/-- The prime `7` is a `(-2)`-Pisano-Legendre prime relative to `(0, 1)` (and is the least such
prime strictly greater than `3`). -/
theorem isPisanoLegendrePrime_zero_one_seven : IsPisanoLegendrePrime 0 1 7 (-2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  rw [pisanoLegendreIndex_apply]
  simp only [pisanoLegendreSet_eq, pisanoHoradam_zero_one_seven, abFib_zero_one_eq_natCast_fib]
  decide +revert

/-- Among odd primes strictly greater than `3`, `7` is the least `(-2)`-Pisano-Legendre prime
relative to `(0, 1)`. -/
theorem least_gt_three_isPisanoLegendrePrime_zero_one_neg_two :
    IsPisanoLegendrePrime 0 1 7 (-2) ∧
      ∀ p, 3 < p → p < 7 → ¬ IsPisanoLegendrePrime 0 1 p (-2) := by
  refine ⟨isPisanoLegendrePrime_zero_one_seven, fun p _ _ hp ↦ ?_⟩
  have hprime := hp.prime
  have hp5 : p = 5 := by interval_cases p <;> first | rfl | (exfalso; revert hprime; decide)
  rw [hp5] at hp
  have h := hp.unique isPisanoLegendrePrime_zero_one_five.2; omega

/-- Exact evaluation $\zeta_{(0, 1)}(-4) = 5$. -/
theorem leastPisanoLegendrePrime_zero_one_neg_four : leastPisanoLegendrePrime 0 1 (-4) = 5 := by
  refine leastPisanoLegendrePrime_eq_of_forall_lt isPisanoLegendrePrime_zero_one_five.2
    fun q _ hp ↦ ?_
  have h3 := hp.three_le; have hprime := hp.prime
  have hq3 : q = 3 := by interval_cases q <;> first | rfl | (exfalso; revert hprime; decide)
  rw [hq3] at hp
  have h := hp.unique isPisanoLegendrePrime_zero_one_three; omega

/-- Exact evaluation $\zeta_{(0, 1)}(0) = 11$. -/
theorem leastPisanoLegendrePrime_zero_one_zero : leastPisanoLegendrePrime 0 1 0 = 11 := by
  refine leastPisanoLegendrePrime_eq_of_forall_lt isPisanoLegendrePrime_zero_one_eleven
    fun q _ hp ↦ ?_
  have h3 := hp.three_le; have hprime := hp.prime
  have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 := by
    interval_cases q <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | (exfalso; revert hprime; decide)
  rcases hq_cases with rfl | rfl | rfl
  · have h := hp.unique isPisanoLegendrePrime_zero_one_three; omega
  · have h := hp.unique isPisanoLegendrePrime_zero_one_five.2; omega
  · have h := hp.unique isPisanoLegendrePrime_zero_one_seven; omega

private lemma isPisanoLegendrePrime_two_one_three : IsPisanoLegendrePrime 2 1 3 (-2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpi : Int.pisanoHoradam 2 1 3 = 8 := by
    rw [Int.pisanoHoradam_two_one_eq_pisanoLucas, ← Nat.pisanoFib_eq_pisanoLucas (by decide)]
    exact Nat.pisanoFib_three
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  rw [pisanoLegendreIndex_apply]; simp only [pisanoLegendreSet_eq, hpi]; decide +revert

/-- Exact evaluation $\zeta_{(2, 1)}(0) = 5$ for the classical Lucas initial pair `(2, 1)`. -/
theorem leastPisanoLegendrePrime_two_one_zero : leastPisanoLegendrePrime 2 1 0 = 5 := by
  refine leastPisanoLegendrePrime_eq_of_forall_lt isPisanoLegendrePrime_two_one_five
    fun q _ hp ↦ ?_
  have h3 := hp.three_le; have hprime := hp.prime
  have hq3 : q = 3 := by interval_cases q <;> first | rfl | (exfalso; revert hprime; decide)
  rw [hq3] at hp
  have h := hp.unique isPisanoLegendrePrime_two_one_three; omega

/-- The finite set $\varpi_{(a, b)}^n(k)$ of all `k`-Pisano-Legendre primes relative to `(a, b)`
satisfying `p ≤ n`. -/
noncomputable def pisanoLegendrePrimesUpTo (a b : ℤ) (n : ℕ) (k : ℤ) : Finset ℕ := by
  classical exact (Finset.range (n + 1)).filter fun p ↦ IsPisanoLegendrePrime a b p k

@[simp] theorem mem_pisanoLegendrePrimesUpTo_iff {a b : ℤ} {n : ℕ} {k : ℤ} {p : ℕ} :
    p ∈ pisanoLegendrePrimesUpTo a b n k ↔ p ≤ n ∧ IsPisanoLegendrePrime a b p k := by
  classical simp [pisanoLegendrePrimesUpTo]

/-- The counting function $\omega_{(a, b)}^n(k) = |\varpi_{(a, b)}^n(k)|$ of `k`-Pisano-Legendre
primes `p ≤ n` relative to `(a, b)`. -/
noncomputable def pisanoLegendrePrimeCount (a b : ℤ) (n : ℕ) (k : ℤ) : ℕ :=
  (pisanoLegendrePrimesUpTo a b n k).card

@[simp] theorem pisanoLegendrePrimeCount_apply (a b : ℤ) (n : ℕ) (k : ℤ) :
    pisanoLegendrePrimeCount a b n k = (pisanoLegendrePrimesUpTo a b n k).card := by rfl

/-- The prime counting function `n ↦ pisanoLegendrePrimeCount a b n k` is monotone in `n`. -/
theorem monotone_pisanoLegendrePrimeCount (a b : ℤ) (k : ℤ) :
    Monotone (fun n ↦ pisanoLegendrePrimeCount a b n k) := by
  intro m n hmn
  simp only [pisanoLegendrePrimeCount_apply]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_pisanoLegendrePrimesUpTo_iff] at hp ⊢
  exact ⟨hp.1.trans hmn, hp.2⟩

/-- Asymptotic monotone convergence $\lim_{n \to \infty} \omega_{(a, b)}^n(k) =
|\vartheta_{(a, b)}(k)|$ in `ℕ∞`. -/
theorem tendsto_pisanoLegendrePrimeCount (a b : ℤ) (k : ℤ) :
    Filter.Tendsto (fun n ↦ (pisanoLegendrePrimeCount a b n k : ℕ∞)) Filter.atTop
      (nhds (pisanoLegendrePrimes a b k).encard) := by
  by_cases hfin : (pisanoLegendrePrimes a b k).Finite
  · let F := hfin.toFinset
    have hencard : (pisanoLegendrePrimes a b k).encard = (F.card : ℕ∞) :=
      hfin.encard_eq_coe_toFinset_card
    rw [hencard, ENat.nhds_natCast, Filter.tendsto_pure]
    refine Filter.eventually_atTop.mpr ⟨F.sup id, fun n hn ↦ ?_⟩
    have heq : pisanoLegendrePrimesUpTo a b n k = F := by
      ext p
      simp only [mem_pisanoLegendrePrimesUpTo_iff, F, Set.Finite.mem_toFinset,
        mem_pisanoLegendrePrimes_iff]
      refine ⟨fun h ↦ h.2, fun hp ↦ ⟨?_, hp⟩⟩
      exact (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hp)).trans hn
    simp [pisanoLegendrePrimeCount_apply, heq]
  · have hinf : (pisanoLegendrePrimes a b k).Infinite := hfin
    rw [hinf.encard_eq, ENat.tendsto_nhds_top_iff_natCast_lt]
    intro m
    obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq (m + 1)
    refine Filter.eventually_atTop.mpr ⟨T.sup id, fun n hn ↦ ?_⟩
    have hTup : T ⊆ pisanoLegendrePrimesUpTo a b n k := fun p hp ↦
      mem_pisanoLegendrePrimesUpTo_iff.mpr
        ⟨(Finset.le_sup (f := id) hp).trans hn, mem_pisanoLegendrePrimes_iff.mp (hTsub hp)⟩
    have hle : m + 1 ≤ pisanoLegendrePrimeCount a b n k := by
      rw [pisanoLegendrePrimeCount_apply, ← hTcard]
      exact Finset.card_le_card hTup
    exact_mod_cast hle

/-! ### 4. Conjectures on `k`-Pisano-Legendre Primes and Classical Fibonacci Equivalence -/

private lemma cardinalMk_eq_aleph0_iff_infinite {α : Type*} [Countable α] (s : Set α) :
    Cardinal.mk s = Cardinal.aleph0 ↔ s.Infinite := by
  constructor
  · intro hcard hfin
    have : Finite s := hfin.to_subtype
    exact (Cardinal.lt_aleph0_of_finite s).ne hcard
  · intro hinf
    have : Infinite s := hinf.to_subtype
    exact Cardinal.mk_eq_aleph0 s

/-- Conjecture that for every nonzero initial pair `(a, b)`, there exists $c \in (0, 1)$ such that
$\zeta_{(a, b)}(k) > c k^2$ for all $k \in \chi(a, b)$. -/
def QuadraticLowerBoundConjecture : Prop :=
  ∀ a b : ℤ, (a, b) ≠ (0, 0) →
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ k ∈ pisanoSet a b, c * (k : ℝ) ^ 2 < (leastPisanoLegendrePrime a b k : ℝ)

@[simp] theorem quadraticLowerBoundConjecture_iff :
    QuadraticLowerBoundConjecture ↔ ∀ a b : ℤ, (a, b) ≠ (0, 0) →
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ k ∈ pisanoSet a b, c * (k : ℝ) ^ 2 < (leastPisanoLegendrePrime a b k : ℝ) := by rfl

/-- Conjecture that for every nonzero initial pair `(a, b)`, the Pisano set $\chi(a, b)$ has
cardinality $\aleph_0$. -/
def InfinitePisanoSetConjecture : Prop :=
  ∀ a b : ℤ, (a, b) ≠ (0, 0) → Cardinal.mk (pisanoSet a b) = Cardinal.aleph0

@[simp] theorem infinitePisanoSetConjecture_iff :
    InfinitePisanoSetConjecture ↔
      ∀ a b : ℤ, (a, b) ≠ (0, 0) → Cardinal.mk (pisanoSet a b) = Cardinal.aleph0 := by rfl

/-- Equivalence between `InfinitePisanoSetConjecture` and infinitude `(pisanoSet a b).Infinite`
for all `(a, b) ≠ (0, 0)`. -/
theorem infinitePisanoSetConjecture_iff_infinite :
    InfinitePisanoSetConjecture ↔ ∀ a b : ℤ, (a, b) ≠ (0, 0) → (pisanoSet a b).Infinite := by
  simp_rw [infinitePisanoSetConjecture_iff, cardinalMk_eq_aleph0_iff_infinite]

/-- Conjecture that for every nonzero initial pair `(a, b)` with $0 \in \chi(a, b)$, the set
$\vartheta_{(a, b)}(0)$ of `0`-Pisano-Legendre primes has cardinality $\aleph_0$. -/
def InfiniteZeroPisanoLegendrePrimesConjecture : Prop :=
  ∀ a b : ℤ, (a, b) ≠ (0, 0) → (0 : ℤ) ∈ pisanoSet a b →
    Cardinal.mk (pisanoLegendrePrimes a b 0) = Cardinal.aleph0

@[simp] theorem infiniteZeroPisanoLegendrePrimesConjecture_iff :
    InfiniteZeroPisanoLegendrePrimesConjecture ↔
      ∀ a b : ℤ, (a, b) ≠ (0, 0) → (0 : ℤ) ∈ pisanoSet a b →
        Cardinal.mk (pisanoLegendrePrimes a b 0) = Cardinal.aleph0 := by rfl

/-- Equivalence between `InfiniteZeroPisanoLegendrePrimesConjecture` and infinitude
`(pisanoLegendrePrimes a b 0).Infinite` whenever `(a, b) ≠ (0, 0)` and `0 ∈ pisanoSet a b`. -/
theorem infiniteZeroPisanoLegendrePrimesConjecture_iff_infinite :
    InfiniteZeroPisanoLegendrePrimesConjecture ↔
      ∀ a b : ℤ, (a, b) ≠ (0, 0) → (0 : ℤ) ∈ pisanoSet a b →
        (pisanoLegendrePrimes a b 0).Infinite := by
  simp_rw [infiniteZeroPisanoLegendrePrimesConjecture_iff, cardinalMk_eq_aleph0_iff_infinite]

/-- Forward implication from $|\vartheta_{(0, 1)}(0)| = \aleph_0$ to infinitude of odd primes `p`
satisfying $|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - 2\epsilon) / 2$ for some
$\epsilon \in \{1, 2, 4\}$. -/
theorem infinite_unlinked_of_card_pisanoLegendrePrimes_zero_eq_aleph0
    (h : Cardinal.mk (pisanoLegendrePrimes 0 1 0) = Cardinal.aleph0) :
    {p : ℕ | ∃ hp : p.Prime, p ≠ 2 ∧ ∃ ε ∈ ({1, 2, 4} : Set ℕ),
      ((@pisanoLegendreSet 0 1 p ⟨hp⟩ (-1)).card : ℚ) =
        ((Int.pisanoHoradam 0 1 p : ℚ) - 2 * (ε : ℚ)) / 2}.Infinite := by
  refine ((cardinalMk_eq_aleph0_iff_infinite _).mp h).mono fun p hp ↦ ?_
  rw [mem_pisanoLegendrePrimes_iff] at hp
  have : Fact p.Prime := ⟨hp.prime⟩
  obtain ⟨ε, hε, hcard⟩ :=
    exists_mem_card_neg_one_of_isPisanoLegendrePrime_zero_one hp.ne_two hp
  refine ⟨hp.prime, hp.ne_two, ε, hε, ?_⟩
  simpa using hcard

/-- Set-level discrepancy at `p = 3`: `3` does not belong to `pisanoLegendrePrimes 0 1 0`, yet `3`
belongs to the unlinked set of odd primes satisfying
$|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - 2\epsilon) / 2$ for some $\epsilon \in \{1, 2, 4\}$. -/
theorem counterexample_pisanoLegendrePrimes_zero_unlinked_set :
    3 ∉ pisanoLegendrePrimes 0 1 0 ∧
      3 ∈ {p : ℕ | ∃ hp : p.Prime, p ≠ 2 ∧ ∃ ε ∈ ({1, 2, 4} : Set ℕ),
        ((@pisanoLegendreSet 0 1 p ⟨hp⟩ (-1)).card : ℚ) =
          ((Int.pisanoHoradam 0 1 p : ℚ) - 2 * (ε : ℚ)) / 2} := by
  obtain ⟨⟨ε, hε, hcard⟩, hnot0⟩ := counterexample_isPisanoLegendrePrime_zero_one_unlinked
  rw [mem_pisanoLegendrePrimes_iff]
  refine ⟨hnot0, Nat.prime_three, by decide, ε, hε, ?_⟩
  simpa using hcard

/-- Repaired biconditional for $|\vartheta_{(0, 1)}(0)| = \aleph_0$ linking
$\epsilon = |\Lambda_0^p(0, 1)| \in \{1, 2, 4\}$. -/
theorem card_pisanoLegendrePrimes_zero_eq_aleph0_iff :
    Cardinal.mk (pisanoLegendrePrimes 0 1 0) = Cardinal.aleph0 ↔
      {p : ℕ | ∃ hp : p.Prime, p ≠ 2 ∧ ∃ ε ∈ ({1, 2, 4} : Set ℕ),
        ε = (@pisanoLegendreSet 0 1 p ⟨hp⟩ 0).card ∧
        ((@pisanoLegendreSet 0 1 p ⟨hp⟩ (-1)).card : ℚ) =
          ((Int.pisanoHoradam 0 1 p : ℚ) - 2 * (ε : ℚ)) / 2}.Infinite := by
  rw [cardinalMk_eq_aleph0_iff_infinite]
  suffices hset : pisanoLegendrePrimes 0 1 0 =
      {p : ℕ | ∃ hp : p.Prime, p ≠ 2 ∧ ∃ ε ∈ ({1, 2, 4} : Set ℕ),
        ε = (@pisanoLegendreSet 0 1 p ⟨hp⟩ 0).card ∧
        ((@pisanoLegendreSet 0 1 p ⟨hp⟩ (-1)).card : ℚ) =
          ((Int.pisanoHoradam 0 1 p : ℚ) - 2 * (ε : ℚ)) / 2} by rw [hset]
  ext p
  simp only [mem_pisanoLegendrePrimes_iff, Set.mem_ofPred_eq]
  constructor
  · intro hp
    have : Fact p.Prime := ⟨hp.prime⟩
    obtain ⟨ε, hε, heq, hcard⟩ :=
      (isPisanoLegendrePrime_zero_one_iff_exists_card_zero hp.ne_two 0).mp hp
    exact ⟨hp.prime, hp.ne_two, ε, hε, heq, by simpa using hcard⟩
  · rintro ⟨hp, hp2, ε, hε, heq, hcard⟩
    have : Fact p.Prime := ⟨hp⟩
    exact (isPisanoLegendrePrime_zero_one_iff_exists_card_zero hp2 0).mpr
      ⟨ε, hε, heq, by simpa using hcard⟩

/-- Pigeonhole form of the classical Fibonacci `0`-PL infinitude equivalence:
$|\vartheta_{(0, 1)}(0)| = \aleph_0$ holds if and only if for some fixed $\epsilon \in \{1, 2, 4\}$
there are infinitely many odd primes `p` with $|\Lambda_0^p(0, 1)| = \epsilon$ and
$|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - 2\epsilon) / 2$. -/
theorem card_pisanoLegendrePrimes_zero_eq_aleph0_iff_exists_mem :
    Cardinal.mk (pisanoLegendrePrimes 0 1 0) = Cardinal.aleph0 ↔
      ∃ ε ∈ ({1, 2, 4} : Set ℕ),
        {p : ℕ | ∃ hp : p.Prime, p ≠ 2 ∧ (@pisanoLegendreSet 0 1 p ⟨hp⟩ 0).card = ε ∧
          ((@pisanoLegendreSet 0 1 p ⟨hp⟩ (-1)).card : ℚ) =
            ((Int.pisanoHoradam 0 1 p : ℚ) - 2 * (ε : ℚ)) / 2}.Infinite := by
  rw [card_pisanoLegendrePrimes_zero_eq_aleph0_iff]
  constructor
  · intro hinf
    by_contra! hfin
    let f : ℕ → Set ℕ := fun ε ↦
      {p : ℕ | ∃ hp : p.Prime, p ≠ 2 ∧ (@pisanoLegendreSet 0 1 p ⟨hp⟩ 0).card = ε ∧
        ((@pisanoLegendreSet 0 1 p ⟨hp⟩ (-1)).card : ℚ) =
          ((Int.pisanoHoradam 0 1 p : ℚ) - 2 * (ε : ℚ)) / 2}
    have hunion : (f 1 ∪ f 2 ∪ f 4).Finite :=
      ((hfin 1 (by simp)).union (hfin 2 (by simp))).union (hfin 4 (by simp))
    have hsub : {p : ℕ | ∃ hp : p.Prime, p ≠ 2 ∧ ∃ ε ∈ ({1, 2, 4} : Set ℕ),
        ε = (@pisanoLegendreSet 0 1 p ⟨hp⟩ 0).card ∧
        ((@pisanoLegendreSet 0 1 p ⟨hp⟩ (-1)).card : ℚ) =
          ((Int.pisanoHoradam 0 1 p : ℚ) - 2 * (ε : ℚ)) / 2} ⊆ f 1 ∪ f 2 ∪ f 4 := by
      rintro p ⟨hp, hp2, ε, hε, heq, hcard⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε
      rcases hε with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hp, hp2, heq.symm, hcard⟩)
      · exact Or.inl (Or.inr ⟨hp, hp2, heq.symm, hcard⟩)
      · exact Or.inr ⟨hp, hp2, heq.symm, hcard⟩
    exact hinf (hunion.subset hsub)
  · rintro ⟨ε, hε, hinf⟩
    refine hinf.mono fun p hp ↦ ?_
    rcases hp with ⟨hp, hp2, heq, hcard⟩
    exact ⟨hp, hp2, ε, hε, heq.symm, hcard⟩

/-! ### 5. Open Questions and Shift-Invariance Resolutions -/

/-- Open question asking whether the quadratic lower-bound constant `c` in
`QuadraticLowerBoundConjecture` can always be chosen in the closed interval `[1 / 100, 1 / 10]`. -/
def ConstantRangeQuestion : Prop :=
  ∀ a b : ℤ, (a, b) ≠ (0, 0) → ∃ c : ℝ, (1 : ℝ) / 100 ≤ c ∧ c ≤ (1 : ℝ) / 10 ∧
    ∀ k ∈ pisanoSet a b, c * (k : ℝ) ^ 2 < (leastPisanoLegendrePrime a b k : ℝ)

@[simp] theorem constantRangeQuestion_iff :
    ConstantRangeQuestion ↔ ∀ a b : ℤ, (a, b) ≠ (0, 0) →
      ∃ c : ℝ, (1 : ℝ) / 100 ≤ c ∧ c ≤ (1 : ℝ) / 10 ∧
        ∀ k ∈ pisanoSet a b, c * (k : ℝ) ^ 2 < (leastPisanoLegendrePrime a b k : ℝ) := by rfl

/-- An affirmative answer to `ConstantRangeQuestion` implies `QuadraticLowerBoundConjecture`. -/
theorem QuadraticLowerBoundConjecture.of_constantRangeQuestion (h : ConstantRangeQuestion) :
    QuadraticLowerBoundConjecture := by
  rw [constantRangeQuestion_iff] at h
  rw [quadraticLowerBoundConjecture_iff]
  intro a b hab
  obtain ⟨c, hlo, hhi, hbound⟩ := h a b hab
  exact ⟨c, by linarith, by linarith, hbound⟩

/-- Open question asking whether $|\vartheta_{(a, b)}(k)| = \aleph_0$ holds for every nonzero
initial pair `(a, b)` and every $k \in \chi(a, b)$. -/
def AllPisanoLegendreFibersInfiniteQuestion : Prop :=
  ∀ a b : ℤ, (a, b) ≠ (0, 0) →
    ∀ k ∈ pisanoSet a b, Cardinal.mk (pisanoLegendrePrimes a b k) = Cardinal.aleph0

@[simp] theorem allPisanoLegendreFibersInfiniteQuestion_iff :
    AllPisanoLegendreFibersInfiniteQuestion ↔ ∀ a b : ℤ, (a, b) ≠ (0, 0) →
      ∀ k ∈ pisanoSet a b, Cardinal.mk (pisanoLegendrePrimes a b k) = Cardinal.aleph0 := by rfl

/-- An affirmative answer to `AllPisanoLegendreFibersInfiniteQuestion` implies
`InfiniteZeroPisanoLegendrePrimesConjecture`. -/
theorem InfiniteZeroPisanoLegendrePrimesConjecture.of_allFibersInfinite
    (h : AllPisanoLegendreFibersInfiniteQuestion) :
    InfiniteZeroPisanoLegendrePrimesConjecture := by
  exact fun a b hab h0 ↦ h a b hab 0 h0

/-- Open question asking whether two distinct nonzero initial pairs `(a₁, b₁)` and `(a₂, b₂)` can
have identical Pisano sets $\chi(a_1, b_1) = \chi(a_2, b_2)$. -/
def EqualPisanoSetsQuestion : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℤ, (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (0, 0) ∧ (a₂, b₂) ≠ (0, 0) ∧
    pisanoSet a₁ b₁ = pisanoSet a₂ b₂

@[simp] theorem equalPisanoSetsQuestion_iff :
    EqualPisanoSetsQuestion ↔ ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (0, 0) ∧ (a₂, b₂) ≠ (0, 0) ∧
        pisanoSet a₁ b₁ = pisanoSet a₂ b₂ := by rfl

/-- Open question asking whether two distinct nonzero initial pairs `(a₁, b₁)` and `(a₂, b₂)` admit
$k_1 \in \chi(a_1, b_1)$ and $k_2 \in \chi(a_2, b_2)$ with equal prime fibers
$\vartheta_{(a_1, b_1)}(k_1) = \vartheta_{(a_2, b_2)}(k_2)$. -/
def EqualPisanoLegendrePrimeSetsQuestion : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℤ, (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (0, 0) ∧ (a₂, b₂) ≠ (0, 0) ∧
    ∃ k₁ ∈ pisanoSet a₁ b₁, ∃ k₂ ∈ pisanoSet a₂ b₂,
      pisanoLegendrePrimes a₁ b₁ k₁ = pisanoLegendrePrimes a₂ b₂ k₂

@[simp] theorem equalPisanoLegendrePrimeSetsQuestion_iff :
    EqualPisanoLegendrePrimeSetsQuestion ↔ ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (0, 0) ∧ (a₂, b₂) ≠ (0, 0) ∧
        ∃ k₁ ∈ pisanoSet a₁ b₁, ∃ k₂ ∈ pisanoSet a₂ b₂,
          pisanoLegendrePrimes a₁ b₁ k₁ = pisanoLegendrePrimes a₂ b₂ k₂ := by rfl

/-- Open question asking, for a fixed positive integer `n`, whether two distinct nonzero initial
pairs `(a₁, b₁)` and `(a₂, b₂)` admit $k_1 \in \chi(a_1, b_1)$ and $k_2 \in \chi(a_2, b_2)$ with
equal bounded prime sets $\varpi_{(a_1, b_1)}^n(k_1) = \varpi_{(a_2, b_2)}^n(k_2)$. -/
def EqualBoundedPisanoLegendrePrimeSetsQuestion (n : ℕ) : Prop :=
  0 < n ∧ ∃ a₁ b₁ a₂ b₂ : ℤ, (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (0, 0) ∧ (a₂, b₂) ≠ (0, 0) ∧
    ∃ k₁ ∈ pisanoSet a₁ b₁, ∃ k₂ ∈ pisanoSet a₂ b₂,
      pisanoLegendrePrimesUpTo a₁ b₁ n k₁ = pisanoLegendrePrimesUpTo a₂ b₂ n k₂

@[simp] theorem equalBoundedPisanoLegendrePrimeSetsQuestion_iff (n : ℕ) :
    EqualBoundedPisanoLegendrePrimeSetsQuestion n ↔ 0 < n ∧ ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (0, 0) ∧ (a₂, b₂) ≠ (0, 0) ∧
        ∃ k₁ ∈ pisanoSet a₁ b₁, ∃ k₂ ∈ pisanoSet a₂ b₂,
          pisanoLegendrePrimesUpTo a₁ b₁ n k₁ = pisanoLegendrePrimesUpTo a₂ b₂ n k₂ := by rfl

/-- Equal prime fibers imply equal bounded prime sets for every `0 < n`. -/
theorem EqualBoundedPisanoLegendrePrimeSetsQuestion.of_equalPrimeSets
    (h : EqualPisanoLegendrePrimeSetsQuestion) {n : ℕ} (hn : 0 < n) :
    EqualBoundedPisanoLegendrePrimeSetsQuestion n := by
  obtain ⟨a₁, b₁, a₂, b₂, hne, h10, h20, k₁, hk₁, k₂, hk₂, hset⟩ := h
  refine ⟨hn, a₁, b₁, a₂, b₂, hne, h10, h20, k₁, hk₁, k₂, hk₂, Finset.ext fun p ↦ ?_⟩
  have hmem := Set.ext_iff.mp hset p; simp only [mem_pisanoLegendrePrimes_iff] at hmem
  simp [mem_pisanoLegendrePrimesUpTo_iff, hmem]

private lemma card_pisanoLegendreSet_shift (a b : ℤ) (p : ℕ) [Fact p.Prime] (j : ℤ) :
    (pisanoLegendreSet b (a + b) p j).card = (pisanoLegendreSet a b p j).card := by
  rw [← card_filter_legendreSym_horadam_shift a b p 1 j]
  refine Finset.card_bij (fun ξ hξ ↦ ⟨ξ, ?_⟩) (fun ξ hξ ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun i hi ↦ ⟨i.val, ?_, rfl⟩)
  · rw [mem_pisanoLegendreSet_iff, Int.pisanoHoradam_shift] at hξ; exact hξ.1
  · rw [mem_pisanoLegendreSet_iff] at hξ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [Int.horadam_succ_eq_shift] using hξ.2⟩
  · rw [Finset.mem_filter] at hi
    exact mem_pisanoLegendreSet_iff.mpr
      ⟨by simpa only [Int.pisanoHoradam_shift] using i.isLt,
        by simpa only [Int.horadam_succ_eq_shift] using hi.2⟩

/-- Shifting `(a, b)` to `(b, a + b)` preserves `IsPisanoLegendrePrime`. -/
theorem isPisanoLegendrePrime_shift (a b : ℤ) (p : ℕ) (k : ℤ) :
    IsPisanoLegendrePrime b (a + b) p k ↔ IsPisanoLegendrePrime a b p k := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    simp only [isPisanoLegendrePrime_iff_of_prime, pisanoLegendreIndex_apply,
      card_pisanoLegendreSet_shift]
  · exact ⟨fun h ↦ absurd h.prime hp, fun h ↦ absurd h.prime hp⟩

/-- Shifting `(a, b)` to `(b, a + b)` preserves the Pisano set $\chi(a, b)$. -/
theorem pisanoSet_shift (a b : ℤ) : pisanoSet b (a + b) = pisanoSet a b := by
  ext k; simp [isPisanoLegendrePrime_shift]

/-- Shifting `(a, b)` to `(b, a + b)` preserves every prime fiber $\vartheta_{(a, b)}(k)$. -/
theorem pisanoLegendrePrimes_shift (a b : ℤ) (k : ℤ) :
    pisanoLegendrePrimes b (a + b) k = pisanoLegendrePrimes a b k := by
  ext p; simp [isPisanoLegendrePrime_shift]

/-- Affirmative resolution of `EqualPisanoSetsQuestion` via `(0, 1)` and `(1, 1)`. -/
theorem equalPisanoSetsQuestion_holds : EqualPisanoSetsQuestion :=
  ⟨0, 1, 1, 1, by decide, by decide, by decide, (pisanoSet_shift 0 1).symm⟩

/-- Affirmative resolution of `EqualPisanoLegendrePrimeSetsQuestion` via `(0, 1)` and `(1, 1)`. -/
theorem equalPisanoLegendrePrimeSetsQuestion_holds : EqualPisanoLegendrePrimeSetsQuestion :=
  ⟨0, 1, 1, 1, by decide, by decide, by decide, 0, zero_mem_pisanoSet_zero_one, 0,
    pisanoSet_shift 0 1 ▸ zero_mem_pisanoSet_zero_one, (pisanoLegendrePrimes_shift 0 1 0).symm⟩

/-- Affirmative resolution of `EqualBoundedPisanoLegendrePrimeSetsQuestion n` for `0 < n`. -/
theorem equalBoundedPisanoLegendrePrimeSetsQuestion_holds {n : ℕ} (hn : 0 < n) :
    EqualBoundedPisanoLegendrePrimeSetsQuestion n :=
  EqualBoundedPisanoLegendrePrimeSetsQuestion.of_equalPrimeSets
    equalPisanoLegendrePrimeSetsQuestion_holds hn

end Papers.arxiv_2601_10561
