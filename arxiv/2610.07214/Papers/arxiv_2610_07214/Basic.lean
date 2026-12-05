module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.ErdosOnePower
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Background, Reduced Coordinate, and Linear-Form Reduction for Primes $p \equiv 7 \pmod{36}$

This module formalizes the foundational definitions and elementary congruences for the one-power
Erdős conjecture restricted to primes $p \equiv 7 \pmod{36}$ (`arXiv:2610.07214`).

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms).

## Main declarations

- **Radical and squarefreeness**: `nat_radical_eq_self_iff_squarefree`,
  `associated_radical_iff_squarefree`, `polynomial_radical_eq_prod_primeFactors`,
  `monic_polynomial_radical`, `polynomial_radical_eq_normalize_iff_squarefree`,
  `polynomial_monic_radical_eq_self_iff_squarefree`, `squarefree_iff_forall_prime_sq_not_dvd`,
  `not_squarefree_iff_exists_prime_sq_dvd`, `int_not_squarefree_iff_exists_prime_sq_dvd`.
- **Chinese Remainder characterization modulo $36$**: `int_modEq_36_iff`, `nat_modEq_36_iff`,
  `exists_eq_36_mul_add_7_of_modEq`, `nat_modEq_36_iff_exists`,
  `int_exists_eq_36_mul_add_7_of_modEq`, `int_modEq_36_iff_exists`.
- **Reduced coordinate $x = (p - 1)/6$**: `xCoord`, `xCoord_def`, `xCoordZ`, `xCoordZ_def`,
  `xCoord_36_mul_add_7`, `xCoordZ_36_mul_add_7`, `xCoord_six_mul_add_one`,
  `xCoordZ_six_mul_add_one`, `intCast_xCoord`, `six_mul_xCoord_add_one`,
  `six_mul_xCoordZ_add_one`, `odd_xCoord`, `odd_xCoordZ`, `xCoord_modEq_three`,
  `xCoordZ_modEq_three`, `coprime_xCoord_six`, `isCoprime_xCoordZ_six`.
- **Reduction to linear forms**:
  - Integer identities: `int_sub_one_eq_of_eq`, `int_sub_two_eq_of_eq`, `int_sub_four_eq_of_eq`,
    `int_sub_eight_eq_of_eq`, `int_sub_two_pow_eq_of_eq`, `int_sub_one_eq`, `int_sub_two_eq`,
    `int_sub_four_eq`, `int_sub_eight_eq`, `int_sub_two_pow_eq`.
  - Natural-number identities: `nat_sub_one_eq_of_eq`, `nat_sub_two_eq_of_eq`,
    `nat_sub_four_eq_of_eq`, `nat_sub_eight_eq_of_eq`, `nat_sub_two_pow_eq_of_eq`, `nat_sub_one_eq`,
    `nat_sub_two_eq`, `nat_sub_four_eq`, `nat_sub_eight_eq`, `nat_sub_two_pow_eq`.
  - Prime-square equivalences: `nat_sq_dvd_sub_one_iff_of_eq`, `nat_sq_dvd_sub_four_iff_of_eq`,
    `nat_sq_dvd_sub_two_iff_of_eq`, `nat_sq_dvd_sub_eight_iff_of_eq`,
    `int_sq_dvd_sub_one_iff_of_eq`, `int_sq_dvd_sub_four_iff_of_eq`,
    `int_sq_dvd_sub_two_iff_of_eq`, `int_sq_dvd_sub_eight_iff_of_eq`, `sq_dvd_sub_one_iff`,
    `sq_dvd_sub_two_iff`, `sq_dvd_sub_four_iff`, `sq_dvd_sub_eight_iff`,
    `int_sq_dvd_sub_one_iff`, `int_sq_dvd_sub_two_iff`, `int_sq_dvd_sub_four_iff`,
    `int_sq_dvd_sub_eight_iff`.
  - Squarefree equivalences and criterion: `int_squarefree_sub_one_iff_of_eq`,
    `int_squarefree_sub_two_iff_of_eq`, `int_squarefree_sub_four_iff_of_eq`,
    `int_squarefree_sub_eight_iff_of_eq`, `int_squarefree_sub_one_iff`,
    `int_squarefree_sub_two_iff`, `int_squarefree_sub_four_iff`, `int_squarefree_sub_eight_iff`,
    `nat_squarefree_sub_one_iff_of_eq`, `nat_squarefree_sub_two_iff_of_eq`,
    `nat_squarefree_sub_four_iff_of_eq`, `nat_squarefree_sub_eight_iff_of_eq`,
    `squarefree_sub_one_iff`, `squarefree_sub_two_iff`, `squarefree_sub_four_iff`,
    `squarefree_sub_eight_iff`, `exists_le_three_squarefree_sub_iff`,
    `isOnePowerSquarefree_of_forms`.
- **Complete failures**: `IsCompleteFailure`, `isCompleteFailure_def`, `isCompleteFailure_iff`,
  `IsCompleteFailure.prime`, `IsCompleteFailure.modEq`, `not_isCompleteFailure_seven`,
  `seven_lt_of_isCompleteFailure`, `forty_three_le_of_isCompleteFailure`,
  `isCompleteFailure_iff_forms`, `isCompleteFailure_iff_no_le_three`.
- **Excluded exponents**: `IsAdmissibleExponent`, `isAdmissibleExponent_def`,
  `isAdmissibleExponent_iff`, `int_nine_dvd_sub_two_pow_iff`, `nat_nine_dvd_sub_two_pow_iff`,
  `int_nine_dvd_sub_two_pow_iff_not_admissible`, `nat_nine_dvd_sub_two_pow_iff_not_admissible`,
  `nat_sub_sixteen_eq_of_eq`, `int_sub_sixteen_eq_of_eq`,
  `exists_eq_36_mul_add_7_and_sub_sixteen`, `not_squarefree_sub_sixteen`,
  `int_not_squarefree_sub_sixteen`, `int_not_four_dvd_sub_two_pow`,
  `nat_not_four_dvd_sub_two_pow`, `five_le_prime_of_sq_dvd_int_sub_two_pow`,
  `five_le_prime_of_sq_dvd_nat_sub_two_pow`, `exists_prime_five_le_sq_dvd_of_not_squarefree_nat`,
  `exists_prime_five_le_sq_dvd_of_not_squarefree_int`.

## Source correspondence

- `Harman-Paquin-arXiv.tex`:
  - `\label{def:squarefree}`: `UniqueFactorizationMonoid.radical` (reused from Mathlib for both
    integers and polynomials), `nat_radical_eq_self_iff_squarefree`,
    `associated_radical_iff_squarefree`, `polynomial_radical_eq_prod_primeFactors`,
    `monic_polynomial_radical`, `polynomial_radical_eq_normalize_iff_squarefree`,
    `polynomial_monic_radical_eq_self_iff_squarefree`, `squarefree_iff_forall_prime_sq_not_dvd`.
  - Section 2 CRT description: `int_modEq_36_iff`, `nat_modEq_36_iff`.
  - `\label{def:x}`: `xCoord`, `xCoordZ`, `six_mul_xCoord_add_one`, `odd_xCoord`,
    `xCoord_modEq_three`, `coprime_xCoord_six`.
  - `\label{lem:forms}`: linear-form identities, prime-square equivalences, squarefree
    equivalences, and `exists_le_three_squarefree_sub_iff`.
  - `\label{def:completefailure}`: `IsCompleteFailure`, `not_isCompleteFailure_seven`,
    `seven_lt_of_isCompleteFailure`, `isCompleteFailure_iff_forms`,
    `isCompleteFailure_iff_no_le_three`.
  - `\label{lem:excluded}`: `IsAdmissibleExponent`, divisibility by $9$ and $4$,
    non-squarefreeness of $p - 16$, and lower bound $q \ge 5$ for obstructing primes.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07214

/-! ### 1. Radical and Squarefreeness -/

/-- A natural number `m` equals its Mathlib radical `UniqueFactorizationMonoid.radical m`
(which equals `∏ p ∈ m.primeFactors, p` by `Nat.radical_eq_prod_primeFactors`) if and only if `m`
is squarefree. -/
theorem nat_radical_eq_self_iff_squarefree {m : ℕ} :
    UniqueFactorizationMonoid.radical m = m ↔ Squarefree m :=
  ⟨fun h ↦ h ▸ UniqueFactorizationMonoid.squarefree_radical,
    fun hm ↦ Nat.radical_eq_prod_primeFactors.trans (Nat.prod_primeFactors_of_squarefree hm)⟩

/-- In any nontrivial normalization UFD (including `ℤ` and `K[X]` over a field `K`), an element is
squarefree if and only if it is associated to its radical `UniqueFactorizationMonoid.radical a`. -/
theorem associated_radical_iff_squarefree {M : Type*} [CommMonoidWithZero M]
    [NormalizationMonoid M] [UniqueFactorizationMonoid M] [Nontrivial M] {a : M} :
    Associated (UniqueFactorizationMonoid.radical a) a ↔ Squarefree a :=
  ⟨fun h ↦ h.squarefree_iff.mp UniqueFactorizationMonoid.squarefree_radical,
    fun ha ↦ UniqueFactorizationMonoid.radical_associated ha.isRadical ha.ne_zero⟩

/-- For a polynomial `F : Polynomial K` over a field, `UniqueFactorizationMonoid.radical F` is
the product of the distinct monic irreducible factors of `F`. -/
theorem polynomial_radical_eq_prod_primeFactors {K : Type*} [Field K] [DecidableEq K]
    (F : Polynomial K) :
    UniqueFactorizationMonoid.radical F =
        ∏ q ∈ UniqueFactorizationMonoid.primeFactors F, q ∧
      (F ≠ 0 → ∀ q ∈ UniqueFactorizationMonoid.primeFactors F,
        Irreducible q ∧ q.Monic ∧ q ∣ F) := by
  refine ⟨rfl, fun hF q hq ↦ ?_⟩
  rw [UniqueFactorizationMonoid.mem_primeFactors, Polynomial.mem_normalizedFactors_iff hF] at hq
  exact hq

/-- The polynomial radical `UniqueFactorizationMonoid.radical F` over a field is monic. -/
theorem monic_polynomial_radical {K : Type*} [Field K] [DecidableEq K] (F : Polynomial K) :
    (UniqueFactorizationMonoid.radical F).Monic := by
  rw [UniqueFactorizationMonoid.radical]
  refine Polynomial.monic_prod_of_monic _ _ fun q hq ↦ ?_
  rcases eq_or_ne F 0 with rfl | hF0
  · simp at hq
  · rw [UniqueFactorizationMonoid.mem_primeFactors,
      Polynomial.mem_normalizedFactors_iff hF0] at hq
    exact hq.2.1

/-- A nonzero polynomial `F : Polynomial K` over a field has radical equal to its monic
normalization `normalize F` if and only if `F` is squarefree. -/
theorem polynomial_radical_eq_normalize_iff_squarefree {K : Type*} [Field K] [DecidableEq K]
    {F : Polynomial K} (hF : F ≠ 0) :
    UniqueFactorizationMonoid.radical F = normalize F ↔ Squarefree F := by
  constructor
  · intro h
    have hassoc : Associated (UniqueFactorizationMonoid.radical F) F :=
      h ▸ (associated_normalize F).symm
    exact hassoc.squarefree_iff.mp UniqueFactorizationMonoid.squarefree_radical
  · intro hsq
    have hassoc : Associated (UniqueFactorizationMonoid.radical F) F :=
      UniqueFactorizationMonoid.radical_associated hsq.isRadical hF
    exact Polynomial.eq_of_monic_of_associated (monic_polynomial_radical F)
      (Polynomial.monic_normalize hF) (hassoc.trans (associated_normalize F))

/-- A monic polynomial `F : Polynomial K` over a field equals its radical if and only if `F` is
squarefree. -/
theorem polynomial_monic_radical_eq_self_iff_squarefree {K : Type*} [Field K] [DecidableEq K]
    {F : Polynomial K} (hF : F.Monic) :
    UniqueFactorizationMonoid.radical F = F ↔ Squarefree F := by
  have h := polynomial_radical_eq_normalize_iff_squarefree hF.ne_zero
  rwa [hF.normalize_eq_self] at h

/-- A natural number `m` is squarefree if and only if no prime square divides `m`. -/
theorem squarefree_iff_forall_prime_sq_not_dvd {m : ℕ} :
    Squarefree m ↔ ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ m := by
  constructor
  · intro hm q hq hdvd
    exact hq.ne_one (Nat.isUnit_iff.mp (hm q (by simpa [sq] using hdvd)))
  · intro h
    rcases eq_or_ne m 0 with rfl | hm0
    · exfalso
      exact h 2 Nat.prime_two (by decide)
    rw [Nat.squarefree_iff_factorization_le_one hm0]
    intro q
    by_cases hq : q.Prime
    · have hndvd : ¬ q ^ 2 ∣ m := h q hq
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) hm0] at hndvd
      have hle : ¬ 2 ≤ m.factorization q := by
        intro h2
        apply hndvd
        intro r
        rw [hq.factorization_pow, Finsupp.single_apply]
        split_ifs with hr
        · subst hr; exact h2
        · exact Nat.zero_le _
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime m hq]

/-- A natural number `m` fails to be squarefree if and only if some prime square divides `m`. -/
theorem not_squarefree_iff_exists_prime_sq_dvd {m : ℕ} :
    ¬ Squarefree m ↔ ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ m := by
  rw [squarefree_iff_forall_prime_sq_not_dvd]
  push Not
  rfl

/-- An integer `m` fails to be squarefree if and only if the square of some prime natural number
divides `m`. -/
theorem int_not_squarefree_iff_exists_prime_sq_dvd {m : ℤ} :
    ¬ Squarefree m ↔ ∃ q : ℕ, q.Prime ∧ (q : ℤ) ^ 2 ∣ m := by
  rw [← Int.squarefree_natAbs, not_squarefree_iff_exists_prime_sq_dvd]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  have hcast : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, Int.natCast_dvd]

/-! ### 2. Chinese Remainder Characterization Modulo 36 -/

/-- Chinese Remainder characterization of `p ≡ 7 [ZMOD 36]` over `ℤ`. -/
theorem int_modEq_36_iff {p : ℤ} :
    p ≡ 7 [ZMOD 36] ↔ p ≡ 3 [ZMOD 4] ∧ p ≡ 7 [ZMOD 9] := by
  rw [Int.ModEq, Int.ModEq, Int.ModEq]
  omega

/-- Chinese Remainder characterization of `p ≡ 7 [MOD 36]` over `ℕ`. -/
theorem nat_modEq_36_iff {p : ℕ} :
    p ≡ 7 [MOD 36] ↔ p ≡ 3 [MOD 4] ∧ p ≡ 7 [MOD 9] := by
  rw [Nat.ModEq, Nat.ModEq, Nat.ModEq]
  omega

/-- Any natural number `p ≡ 7 [MOD 36]` can be written as `p = 36 * k + 7` for some `k : ℕ`. -/
theorem exists_eq_36_mul_add_7_of_modEq {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    ∃ k : ℕ, p = 36 * k + 7 := by
  rw [Nat.ModEq] at hp
  refine ⟨p / 36, ?_⟩
  omega

/-- Characterization of `p ≡ 7 [MOD 36]` over `ℕ` as `∃ k : ℕ, p = 36 * k + 7`. -/
theorem nat_modEq_36_iff_exists {p : ℕ} :
    p ≡ 7 [MOD 36] ↔ ∃ k : ℕ, p = 36 * k + 7 := by
  constructor
  · exact exists_eq_36_mul_add_7_of_modEq
  · rintro ⟨k, rfl⟩
    rw [Nat.ModEq]
    omega

/-- Any integer `p ≡ 7 [ZMOD 36]` can be written as `p = 36 * k + 7` for some `k : ℤ`. -/
theorem int_exists_eq_36_mul_add_7_of_modEq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    ∃ k : ℤ, p = 36 * k + 7 := by
  rw [Int.ModEq] at hp
  refine ⟨(p - 7) / 36, ?_⟩
  omega

/-- Characterization of `p ≡ 7 [ZMOD 36]` over `ℤ` as `∃ k : ℤ, p = 36 * k + 7`. -/
theorem int_modEq_36_iff_exists {p : ℤ} :
    p ≡ 7 [ZMOD 36] ↔ ∃ k : ℤ, p = 36 * k + 7 := by
  constructor
  · exact int_exists_eq_36_mul_add_7_of_modEq
  · rintro ⟨k, rfl⟩
    rw [Int.ModEq]
    omega

/-! ### 3. Reduced Coordinate $x = (p - 1) / 6$ -/

/-- The reduced coordinate `x = (p - 1) / 6` associated with `p : ℕ`. -/
def xCoord (p : ℕ) : ℕ :=
  (p - 1) / 6

/-- Definitional equality for `xCoord`. -/
theorem xCoord_def (p : ℕ) : xCoord p = (p - 1) / 6 :=
  rfl

/-- The integer reduced coordinate `x = (p - 1) / 6` associated with `p : ℤ`. -/
def xCoordZ (p : ℤ) : ℤ :=
  (p - 1) / 6

/-- Definitional equality for `xCoordZ`. -/
theorem xCoordZ_def (p : ℤ) : xCoordZ p = (p - 1) / 6 :=
  rfl

/-- Evaluation of `xCoord` at `36 * k + 7`. -/
@[simp, grind =]
theorem xCoord_36_mul_add_7 (k : ℕ) : xCoord (36 * k + 7) = 6 * k + 1 := by
  rw [xCoord_def]
  omega

/-- Evaluation of `xCoordZ` at `36 * k + 7`. -/
@[simp, grind =]
theorem xCoordZ_36_mul_add_7 (k : ℤ) : xCoordZ (36 * k + 7) = 6 * k + 1 := by
  rw [xCoordZ_def]
  omega

/-- Evaluation of `xCoord` at `6 * x + 1`. -/
@[simp, grind =]
theorem xCoord_six_mul_add_one (x : ℕ) : xCoord (6 * x + 1) = x := by
  rw [xCoord_def]
  omega

/-- Evaluation of `xCoordZ` at `6 * x + 1`. -/
@[simp, grind =]
theorem xCoordZ_six_mul_add_one (x : ℤ) : xCoordZ (6 * x + 1) = x := by
  rw [xCoordZ_def]
  omega

/-- Compatibility between `xCoord` and `xCoordZ` for `1 ≤ p`. -/
theorem intCast_xCoord {p : ℕ} (hp : 1 ≤ p) :
    ((xCoord p : ℕ) : ℤ) = xCoordZ (p : ℤ) := by
  rw [xCoord_def, xCoordZ_def]
  omega

/-- Reconstruction identity `6 * xCoord p + 1 = p` for `p ≡ 7 [MOD 36]`. -/
theorem six_mul_xCoord_add_one {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    6 * xCoord p + 1 = p := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoord_36_mul_add_7]
  ring

/-- Reconstruction identity `6 * xCoordZ p + 1 = p` over `ℤ` for `p ≡ 7 [ZMOD 36]`. -/
theorem six_mul_xCoordZ_add_one {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    6 * xCoordZ p + 1 = p := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoordZ_36_mul_add_7]
  ring

/-- For `p ≡ 7 [MOD 36]`, the reduced coordinate `xCoord p` is odd. -/
theorem odd_xCoord {p : ℕ} (hp : p ≡ 7 [MOD 36]) : Odd (xCoord p) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoord_36_mul_add_7]
  exact ⟨3 * k, by ring⟩

/-- For `p ≡ 7 [ZMOD 36]`, the integer reduced coordinate `xCoordZ p` is odd. -/
theorem odd_xCoordZ {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) : Odd (xCoordZ p) := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoordZ_36_mul_add_7]
  exact ⟨3 * k, by ring⟩

/-- For `p ≡ 7 [MOD 36]`, `xCoord p ≡ 1 [MOD 3]`. -/
theorem xCoord_modEq_three {p : ℕ} (hp : p ≡ 7 [MOD 36]) : xCoord p ≡ 1 [MOD 3] := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoord_36_mul_add_7, Nat.ModEq]
  omega

/-- For `p ≡ 7 [ZMOD 36]`, `xCoordZ p ≡ 1 [ZMOD 3]`. -/
theorem xCoordZ_modEq_three {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) : xCoordZ p ≡ 1 [ZMOD 3] := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoordZ_36_mul_add_7, Int.ModEq]
  omega

private lemma nat_coprime_six_mul_add_one_six (k : ℕ) : Nat.Coprime (6 * k + 1) 6 := by
  rw [add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left 6

private lemma nat_coprime_two_mul_sub_one_three (k : ℕ) :
    Nat.Coprime (2 * (6 * k + 1) - 1) 3 := by
  have h : 2 * (6 * k + 1) - 1 = 1 + 3 * (4 * k) := by omega
  rw [h, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left 3

/-- For `p ≡ 7 [MOD 36]`, `xCoord p` is coprime to `6`. -/
theorem coprime_xCoord_six {p : ℕ} (hp : p ≡ 7 [MOD 36]) : Nat.Coprime (xCoord p) 6 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoord_36_mul_add_7]
  exact nat_coprime_six_mul_add_one_six k

/-- For `p ≡ 7 [ZMOD 36]`, `xCoordZ p` is coprime to `6` in `ℤ`. -/
theorem isCoprime_xCoordZ_six {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) : IsCoprime (xCoordZ p) 6 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoordZ_36_mul_add_7]
  exact ⟨1, -k, by ring⟩

/-! ### 4. Reduction to Linear Forms -/

/-- Integer remainder identity `p - 1 = 6 * x` for `p = 36 * k + 7` and `x = 6 * k + 1`. -/
theorem int_sub_one_eq_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 1 = 6 * x := by
  subst hp hx
  ring

/-- Integer remainder identity `p - 2 = 6 * x - 1` for `p = 36 * k + 7` and `x = 6 * k + 1`. -/
theorem int_sub_two_eq_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 2 = 6 * x - 1 := by
  subst hp hx
  ring

/-- Integer remainder identity `p - 4 = 3 * (2 * x - 1)` for `p = 36 * k + 7` and
`x = 6 * k + 1`. -/
theorem int_sub_four_eq_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 4 = 3 * (2 * x - 1) := by
  subst hp hx
  ring

/-- Integer remainder identity `p - 8 = 6 * x - 7` for `p = 36 * k + 7` and `x = 6 * k + 1`. -/
theorem int_sub_eight_eq_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 8 = 6 * x - 7 := by
  subst hp hx
  ring

/-- General integer remainder identity `p - 2 ^ a = 6 * x - (2 ^ a - 1)` for `p = 36 * k + 7`
and `x = 6 * k + 1`. -/
theorem int_sub_two_pow_eq_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    (a : ℕ) : p - (2 : ℤ) ^ a = 6 * x - ((2 : ℤ) ^ a - 1) := by
  subst hp hx
  ring

/-- Integer remainder identity `p - 1 = 6 * xCoordZ p` for `p ≡ 7 [ZMOD 36]`. -/
theorem int_sub_one_eq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    p - 1 = 6 * xCoordZ p := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sub_one_eq_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Integer remainder identity `p - 2 = 6 * xCoordZ p - 1` for `p ≡ 7 [ZMOD 36]`. -/
theorem int_sub_two_eq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    p - 2 = 6 * xCoordZ p - 1 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sub_two_eq_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Integer remainder identity `p - 4 = 3 * (2 * xCoordZ p - 1)` for `p ≡ 7 [ZMOD 36]`. -/
theorem int_sub_four_eq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    p - 4 = 3 * (2 * xCoordZ p - 1) := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sub_four_eq_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Integer remainder identity `p - 8 = 6 * xCoordZ p - 7` for `p ≡ 7 [ZMOD 36]`. -/
theorem int_sub_eight_eq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    p - 8 = 6 * xCoordZ p - 7 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sub_eight_eq_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- General integer remainder identity `p - 2 ^ a = 6 * xCoordZ p - (2 ^ a - 1)` for
`p ≡ 7 [ZMOD 36]`. -/
theorem int_sub_two_pow_eq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) (a : ℕ) :
    p - (2 : ℤ) ^ a = 6 * xCoordZ p - ((2 : ℤ) ^ a - 1) := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sub_two_pow_eq_of_eq rfl (xCoordZ_36_mul_add_7 k) a

/-- Natural-number remainder identity `p - 1 = 6 * x` for `p = 36 * k + 7` and `x = 6 * k + 1`. -/
theorem nat_sub_one_eq_of_eq {p x k : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 1 = 6 * x := by
  omega

/-- Natural-number remainder identity `p - 2 = 6 * x - 1` for `p = 36 * k + 7` and
`x = 6 * k + 1`. -/
theorem nat_sub_two_eq_of_eq {p x k : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 2 = 6 * x - 1 := by
  omega

/-- Natural-number remainder identity `p - 4 = 3 * (2 * x - 1)` for `p = 36 * k + 7` and
`x = 6 * k + 1`. -/
theorem nat_sub_four_eq_of_eq {p x k : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 4 = 3 * (2 * x - 1) := by
  omega

/-- Natural-number remainder identity `p - 8 = 6 * x - 7` for `p = 36 * k + 7` and
`x = 6 * k + 1`. -/
theorem nat_sub_eight_eq_of_eq {p x k : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 8 = 6 * x - 7 := by
  omega

/-- General natural-number remainder identity `p - 2 ^ a = 6 * x - (2 ^ a - 1)` for
`p = 36 * k + 7`, `x = 6 * k + 1`, and `2 ^ a ≤ p`. -/
theorem nat_sub_two_pow_eq_of_eq {p x k a : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    (ha : 2 ^ a ≤ p) : p - 2 ^ a = 6 * x - (2 ^ a - 1) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

/-- Natural-number remainder identity `p - 1 = 6 * xCoord p` for `p ≡ 7 [MOD 36]`. -/
theorem nat_sub_one_eq {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    p - 1 = 6 * xCoord p := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sub_one_eq_of_eq rfl (xCoord_36_mul_add_7 k)

/-- Natural-number remainder identity `p - 2 = 6 * xCoord p - 1` for `p ≡ 7 [MOD 36]`. -/
theorem nat_sub_two_eq {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    p - 2 = 6 * xCoord p - 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sub_two_eq_of_eq rfl (xCoord_36_mul_add_7 k)

/-- Natural-number remainder identity `p - 4 = 3 * (2 * xCoord p - 1)` for `p ≡ 7 [MOD 36]`. -/
theorem nat_sub_four_eq {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    p - 4 = 3 * (2 * xCoord p - 1) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sub_four_eq_of_eq rfl (xCoord_36_mul_add_7 k)

/-- Natural-number remainder identity `p - 8 = 6 * xCoord p - 7` for `p ≡ 7 [MOD 36]`. -/
theorem nat_sub_eight_eq {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    p - 8 = 6 * xCoord p - 7 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sub_eight_eq_of_eq rfl (xCoord_36_mul_add_7 k)

/-- General natural-number remainder identity `p - 2 ^ a = 6 * xCoord p - (2 ^ a - 1)` for
`p ≡ 7 [MOD 36]` and `2 ^ a ≤ p`. -/
theorem nat_sub_two_pow_eq {p a : ℕ} (hp : p ≡ 7 [MOD 36]) (ha : 2 ^ a ≤ p) :
    p - 2 ^ a = 6 * xCoord p - (2 ^ a - 1) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sub_two_pow_eq_of_eq rfl (xCoord_36_mul_add_7 k) ha

private lemma prime_five_le_coprime_six {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Nat.Coprime q 6 := by
  have h2 : ¬ q ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h3 : ¬ q ∣ 3 := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  exact (hq.coprime_iff_not_dvd.mpr h2).mul_right (hq.coprime_iff_not_dvd.mpr h3)

private lemma prime_five_le_coprime_three {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Nat.Coprime q 3 :=
  hq.coprime_iff_not_dvd.mpr fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) h
    omega

/-- Over `ℕ`, for any prime `q ≥ 5`, `p = 36 * k + 7`, and `x = 6 * k + 1`, we have
`q ^ 2 ∣ p - 1 ↔ q ^ 2 ∣ x`. -/
theorem nat_sq_dvd_sub_one_iff_of_eq {p x k q : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    q ^ 2 ∣ p - 1 ↔ q ^ 2 ∣ x := by
  rw [nat_sub_one_eq_of_eq hp hx]
  exact ((prime_five_le_coprime_six hq hq5).pow_left 2).dvd_mul_left

/-- Over `ℕ`, for any prime `q ≥ 5`, `p = 36 * k + 7`, and `x = 6 * k + 1`, we have
`q ^ 2 ∣ p - 4 ↔ q ^ 2 ∣ 2 * x - 1`. -/
theorem nat_sq_dvd_sub_four_iff_of_eq {p x k q : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    q ^ 2 ∣ p - 4 ↔ q ^ 2 ∣ 2 * x - 1 := by
  rw [nat_sub_four_eq_of_eq hp hx]
  exact ((prime_five_le_coprime_three hq hq5).pow_left 2).dvd_mul_left

/-- Over `ℕ`, for `p = 36 * k + 7` and `x = 6 * k + 1`, `q ^ 2 ∣ p - 2 ↔ q ^ 2 ∣ 6 * x - 1`. -/
theorem nat_sq_dvd_sub_two_iff_of_eq {p x k q : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    q ^ 2 ∣ p - 2 ↔ q ^ 2 ∣ 6 * x - 1 := by
  rw [nat_sub_two_eq_of_eq hp hx]

/-- Over `ℕ`, for `p = 36 * k + 7` and `x = 6 * k + 1`, `q ^ 2 ∣ p - 8 ↔ q ^ 2 ∣ 6 * x - 7`. -/
theorem nat_sq_dvd_sub_eight_iff_of_eq {p x k q : ℕ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    q ^ 2 ∣ p - 8 ↔ q ^ 2 ∣ 6 * x - 7 := by
  rw [nat_sub_eight_eq_of_eq hp hx]

/-- Over `ℤ`, for any prime `q ≥ 5`, `p = 36 * k + 7`, and `x = 6 * k + 1`, we have
`(q : ℤ) ^ 2 ∣ p - 1 ↔ (q : ℤ) ^ 2 ∣ x`. -/
theorem int_sq_dvd_sub_one_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (q : ℤ) ^ 2 ∣ p - 1 ↔ (q : ℤ) ^ 2 ∣ x := by
  rw [int_sub_one_eq_of_eq hp hx]
  have hcop : IsCoprime ((q : ℤ) ^ 2) 6 :=
    (Nat.isCoprime_iff_coprime.mpr (prime_five_le_coprime_six hq hq5)).pow_left
  exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h 6⟩

/-- Over `ℤ`, for any prime `q ≥ 5`, `p = 36 * k + 7`, and `x = 6 * k + 1`, we have
`(q : ℤ) ^ 2 ∣ p - 4 ↔ (q : ℤ) ^ 2 ∣ 2 * x - 1`. -/
theorem int_sq_dvd_sub_four_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (q : ℤ) ^ 2 ∣ p - 4 ↔ (q : ℤ) ^ 2 ∣ 2 * x - 1 := by
  rw [int_sub_four_eq_of_eq hp hx]
  have hcop : IsCoprime ((q : ℤ) ^ 2) 3 :=
    (Nat.isCoprime_iff_coprime.mpr (prime_five_le_coprime_three hq hq5)).pow_left
  exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h 3⟩

/-- Over `ℤ`, for `p = 36 * k + 7` and `x = 6 * k + 1`,
`(q : ℤ) ^ 2 ∣ p - 2 ↔ (q : ℤ) ^ 2 ∣ 6 * x - 1`. -/
theorem int_sq_dvd_sub_two_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    (q : ℕ) :
    (q : ℤ) ^ 2 ∣ p - 2 ↔ (q : ℤ) ^ 2 ∣ 6 * x - 1 := by
  rw [int_sub_two_eq_of_eq hp hx]

/-- Over `ℤ`, for `p = 36 * k + 7` and `x = 6 * k + 1`,
`(q : ℤ) ^ 2 ∣ p - 8 ↔ (q : ℤ) ^ 2 ∣ 6 * x - 7`. -/
theorem int_sq_dvd_sub_eight_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    (q : ℕ) :
    (q : ℤ) ^ 2 ∣ p - 8 ↔ (q : ℤ) ^ 2 ∣ 6 * x - 7 := by
  rw [int_sub_eight_eq_of_eq hp hx]

/-- For `p ≡ 7 [MOD 36]` and prime `q ≥ 5`, `q ^ 2 ∣ p - 1 ↔ q ^ 2 ∣ xCoord p`. -/
theorem sq_dvd_sub_one_iff {p q : ℕ} (hp : p ≡ 7 [MOD 36]) (hq : q.Prime) (hq5 : 5 ≤ q) :
    q ^ 2 ∣ p - 1 ↔ q ^ 2 ∣ xCoord p := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sq_dvd_sub_one_iff_of_eq rfl (xCoord_36_mul_add_7 k) hq hq5

/-- For `p ≡ 7 [MOD 36]`, `q ^ 2 ∣ p - 2 ↔ q ^ 2 ∣ 6 * xCoord p - 1`. -/
theorem sq_dvd_sub_two_iff {p q : ℕ} (hp : p ≡ 7 [MOD 36]) :
    q ^ 2 ∣ p - 2 ↔ q ^ 2 ∣ 6 * xCoord p - 1 := by
  rw [nat_sub_two_eq hp]

/-- For `p ≡ 7 [MOD 36]` and prime `q ≥ 5`, `q ^ 2 ∣ p - 4 ↔ q ^ 2 ∣ 2 * xCoord p - 1`. -/
theorem sq_dvd_sub_four_iff {p q : ℕ} (hp : p ≡ 7 [MOD 36]) (hq : q.Prime) (hq5 : 5 ≤ q) :
    q ^ 2 ∣ p - 4 ↔ q ^ 2 ∣ 2 * xCoord p - 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sq_dvd_sub_four_iff_of_eq rfl (xCoord_36_mul_add_7 k) hq hq5

/-- For `p ≡ 7 [MOD 36]`, `q ^ 2 ∣ p - 8 ↔ q ^ 2 ∣ 6 * xCoord p - 7`. -/
theorem sq_dvd_sub_eight_iff {p q : ℕ} (hp : p ≡ 7 [MOD 36]) :
    q ^ 2 ∣ p - 8 ↔ q ^ 2 ∣ 6 * xCoord p - 7 := by
  rw [nat_sub_eight_eq hp]

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]` and prime `q ≥ 5`,
`(q : ℤ) ^ 2 ∣ p - 1 ↔ (q : ℤ) ^ 2 ∣ xCoordZ p`. -/
theorem int_sq_dvd_sub_one_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) {q : ℕ} (hq : q.Prime)
    (hq5 : 5 ≤ q) :
    (q : ℤ) ^ 2 ∣ p - 1 ↔ (q : ℤ) ^ 2 ∣ xCoordZ p := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sq_dvd_sub_one_iff_of_eq rfl (xCoordZ_36_mul_add_7 k) hq hq5

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]`, `(q : ℤ) ^ 2 ∣ p - 2 ↔ (q : ℤ) ^ 2 ∣ 6 * xCoordZ p - 1`. -/
theorem int_sq_dvd_sub_two_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) (q : ℕ) :
    (q : ℤ) ^ 2 ∣ p - 2 ↔ (q : ℤ) ^ 2 ∣ 6 * xCoordZ p - 1 := by
  rw [int_sub_two_eq hp]

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]` and prime `q ≥ 5`,
`(q : ℤ) ^ 2 ∣ p - 4 ↔ (q : ℤ) ^ 2 ∣ 2 * xCoordZ p - 1`. -/
theorem int_sq_dvd_sub_four_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) {q : ℕ} (hq : q.Prime)
    (hq5 : 5 ≤ q) :
    (q : ℤ) ^ 2 ∣ p - 4 ↔ (q : ℤ) ^ 2 ∣ 2 * xCoordZ p - 1 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sq_dvd_sub_four_iff_of_eq rfl (xCoordZ_36_mul_add_7 k) hq hq5

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]`, `(q : ℤ) ^ 2 ∣ p - 8 ↔ (q : ℤ) ^ 2 ∣ 6 * xCoordZ p - 7`. -/
theorem int_sq_dvd_sub_eight_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) (q : ℕ) :
    (q : ℤ) ^ 2 ∣ p - 8 ↔ (q : ℤ) ^ 2 ∣ 6 * xCoordZ p - 7 := by
  rw [int_sub_eight_eq hp]

private lemma squarefree_six_nat : Squarefree (6 : ℕ) := by
  have h : (6 : ℕ) = 2 * 3 := rfl
  rw [h, Nat.squarefree_mul (by decide : Nat.Coprime 2 3)]
  exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private lemma squarefree_six_int : Squarefree (6 : ℤ) :=
  Int.squarefree_natCast.mpr squarefree_six_nat

private lemma squarefree_three_int : Squarefree (3 : ℤ) :=
  Int.squarefree_natCast.mpr Nat.prime_three.squarefree

/-- Over `ℤ`, for all `k : ℤ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 1) ↔ Squarefree x`. -/
theorem int_squarefree_sub_one_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 1) ↔ Squarefree x := by
  rw [int_sub_one_eq_of_eq hp hx, squarefree_mul_iff]
  have hrel : IsRelPrime (6 : ℤ) x := by
    subst hx
    have hcop : IsCoprime (6 : ℤ) (6 * k + 1) := ⟨-k, 1, by ring⟩
    exact hcop.isRelPrime
  simp [hrel, squarefree_six_int]

/-- Over `ℤ`, for all `k : ℤ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 2) ↔ Squarefree (6 * x - 1)`. -/
theorem int_squarefree_sub_two_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 2) ↔ Squarefree (6 * x - 1) := by
  rw [int_sub_two_eq_of_eq hp hx]

/-- Over `ℤ`, for all `k : ℤ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 4) ↔ Squarefree (2 * x - 1)`. -/
theorem int_squarefree_sub_four_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 4) ↔ Squarefree (2 * x - 1) := by
  rw [int_sub_four_eq_of_eq hp hx, squarefree_mul_iff]
  have hrel : IsRelPrime (3 : ℤ) (2 * x - 1) := by
    subst hx
    have hcop : IsCoprime (3 : ℤ) (2 * (6 * k + 1) - 1) := ⟨-4 * k, 1, by ring⟩
    exact hcop.isRelPrime
  simp [hrel, squarefree_three_int]

/-- Over `ℤ`, for all `k : ℤ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 8) ↔ Squarefree (6 * x - 7)`. -/
theorem int_squarefree_sub_eight_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 8) ↔ Squarefree (6 * x - 7) := by
  rw [int_sub_eight_eq_of_eq hp hx]

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]`, `Squarefree (p - 1) ↔ Squarefree (xCoordZ p)`. -/
theorem int_squarefree_sub_one_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    Squarefree (p - 1) ↔ Squarefree (xCoordZ p) := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_squarefree_sub_one_iff_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]`, `Squarefree (p - 2) ↔ Squarefree (6 * xCoordZ p - 1)`. -/
theorem int_squarefree_sub_two_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    Squarefree (p - 2) ↔ Squarefree (6 * xCoordZ p - 1) := by
  rw [int_sub_two_eq hp]

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]`, `Squarefree (p - 4) ↔ Squarefree (2 * xCoordZ p - 1)`. -/
theorem int_squarefree_sub_four_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    Squarefree (p - 4) ↔ Squarefree (2 * xCoordZ p - 1) := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_squarefree_sub_four_iff_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]`, `Squarefree (p - 8) ↔ Squarefree (6 * xCoordZ p - 7)`. -/
theorem int_squarefree_sub_eight_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    Squarefree (p - 8) ↔ Squarefree (6 * xCoordZ p - 7) := by
  rw [int_sub_eight_eq hp]

/-- Over `ℕ`, for all `k : ℕ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 1) ↔ Squarefree x`. -/
theorem nat_squarefree_sub_one_iff_of_eq {p x k : ℕ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 1) ↔ Squarefree x := by
  rw [nat_sub_one_eq_of_eq hp hx]
  have hcop : Nat.Coprime 6 x := by
    subst hx
    exact (nat_coprime_six_mul_add_one_six k).symm
  rw [Nat.squarefree_mul hcop]
  simp [squarefree_six_nat]

/-- Over `ℕ`, for all `k : ℕ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 2) ↔ Squarefree (6 * x - 1)`. -/
theorem nat_squarefree_sub_two_iff_of_eq {p x k : ℕ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 2) ↔ Squarefree (6 * x - 1) := by
  rw [nat_sub_two_eq_of_eq hp hx]

/-- Over `ℕ`, for all `k : ℕ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 4) ↔ Squarefree (2 * x - 1)`. -/
theorem nat_squarefree_sub_four_iff_of_eq {p x k : ℕ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 4) ↔ Squarefree (2 * x - 1) := by
  rw [nat_sub_four_eq_of_eq hp hx]
  have hcop : Nat.Coprime 3 (2 * x - 1) := by
    subst hx
    exact (nat_coprime_two_mul_sub_one_three k).symm
  rw [Nat.squarefree_mul hcop]
  simp [Nat.prime_three.squarefree]

/-- Over `ℕ`, for `1 ≤ k` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 8) ↔ Squarefree (6 * x - 7)`. -/
theorem nat_squarefree_sub_eight_iff_of_eq {p x k : ℕ} (hk : 1 ≤ k) (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 8) ↔ Squarefree (6 * x - 7) := by
  have heq : p - 8 = 6 * x - 7 := by omega
  rw [heq]

/-- Over `ℕ`, for `p ≡ 7 [MOD 36]`, `Squarefree (p - 1) ↔ Squarefree (xCoord p)`. -/
theorem squarefree_sub_one_iff {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    Squarefree (p - 1) ↔ Squarefree (xCoord p) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_squarefree_sub_one_iff_of_eq rfl (xCoord_36_mul_add_7 k)

/-- Over `ℕ`, for `p ≡ 7 [MOD 36]`, `Squarefree (p - 2) ↔ Squarefree (6 * xCoord p - 1)`. -/
theorem squarefree_sub_two_iff {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    Squarefree (p - 2) ↔ Squarefree (6 * xCoord p - 1) := by
  rw [nat_sub_two_eq hp]

/-- Over `ℕ`, for `p ≡ 7 [MOD 36]`, `Squarefree (p - 4) ↔ Squarefree (2 * xCoord p - 1)`. -/
theorem squarefree_sub_four_iff {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    Squarefree (p - 4) ↔ Squarefree (2 * xCoord p - 1) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_squarefree_sub_four_iff_of_eq rfl (xCoord_36_mul_add_7 k)

/-- Over `ℕ`, for `p ≡ 7 [MOD 36]` with `8 < p`,
`Squarefree (p - 8) ↔ Squarefree (6 * xCoord p - 7)`. -/
theorem squarefree_sub_eight_iff {p : ℕ} (hp : p ≡ 7 [MOD 36]) (hp8 : 8 < p) :
    Squarefree (p - 8) ↔ Squarefree (6 * xCoord p - 7) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  have hk : 1 ≤ k := by omega
  rw [xCoord_36_mul_add_7]
  exact nat_squarefree_sub_eight_iff_of_eq hk rfl rfl

/-- For every `p ≡ 7 [MOD 36]` (including `p = 7`), there exists `a ≤ 3` with `2 ^ a < p` and
`Squarefree (p - 2 ^ a)` if and only if at least one of the four linear forms `xCoord p`,
`6 * xCoord p - 1`, `2 * xCoord p - 1`, or `6 * xCoord p - 7` is squarefree. -/
theorem exists_le_three_squarefree_sub_iff {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    (∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)) ↔
      (Squarefree (xCoord p) ∨ Squarefree (6 * xCoord p - 1) ∨
        Squarefree (2 * xCoord p - 1) ∨ Squarefree (6 * xCoord p - 7)) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoord_36_mul_add_7]
  have h0 : Squarefree (36 * k + 7 - 1) ↔ Squarefree (6 * k + 1) :=
    nat_squarefree_sub_one_iff_of_eq rfl rfl
  have h1 : Squarefree (36 * k + 7 - 2) ↔ Squarefree (6 * (6 * k + 1) - 1) :=
    nat_squarefree_sub_two_iff_of_eq rfl rfl
  have h2 : Squarefree (36 * k + 7 - 4) ↔ Squarefree (2 * (6 * k + 1) - 1) :=
    nat_squarefree_sub_four_iff_of_eq rfl rfl
  have h3 : (2 ^ 3 < 36 * k + 7 ∧ Squarefree (36 * k + 7 - 2 ^ 3)) ↔
      Squarefree (6 * (6 * k + 1) - 7) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hlt : 2 ^ 3 < 36 * k + 7 := by omega
      have hsq : Squarefree (36 * k + 7 - 2 ^ 3) ↔ Squarefree (6 * (6 * k + 1) - 7) :=
        nat_squarefree_sub_eight_iff_of_eq hk1 rfl rfl
      exact ⟨fun ⟨_, h⟩ ↦ hsq.mp h, fun h ↦ ⟨hlt, hsq.mpr h⟩⟩
  constructor
  · rintro ⟨a, ha, hlt, hsq⟩
    interval_cases a
    · exact Or.inl (h0.mp (by simpa using hsq))
    · exact Or.inr (Or.inl (h1.mp (by simpa using hsq)))
    · exact Or.inr (Or.inr (Or.inl (h2.mp (by simpa using hsq))))
    · exact Or.inr (Or.inr (Or.inr (h3.mp ⟨hlt, hsq⟩)))
  · rintro (hs | hs | hs | hs)
    · exact ⟨0, by omega, by omega, by simpa using h0.mpr hs⟩
    · exact ⟨1, by omega, by omega, by simpa using h1.mpr hs⟩
    · exact ⟨2, by omega, by omega, by simpa using h2.mpr hs⟩
    · obtain ⟨hlt, hsq⟩ := h3.mpr hs
      exact ⟨3, by omega, hlt, hsq⟩

/-- If `p ≡ 7 [MOD 36]` and at least one of the four linear forms `xCoord p`, `6 * xCoord p - 1`,
`2 * xCoord p - 1`, or `6 * xCoord p - 7` is squarefree, then `p` admits a one-power squarefree
representation. -/
theorem isOnePowerSquarefree_of_forms {p : ℕ} (hp : p ≡ 7 [MOD 36])
    (hforms : Squarefree (xCoord p) ∨ Squarefree (6 * xCoord p - 1) ∨
      Squarefree (2 * xCoord p - 1) ∨ Squarefree (6 * xCoord p - 7)) :
    Nat.IsOnePowerSquarefree p := by
  obtain ⟨a, _, hlt, hsq⟩ := (exists_le_three_squarefree_sub_iff hp).mpr hforms
  exact Nat.isOnePowerSquarefree_of_squarefree_sub hlt hsq

/-! ### 5. Complete Failures -/

/-- A prime `p ≡ 7 [MOD 36]` is a *complete failure* if none of the four candidate remainders
`p - 1`, `p - 2`, `p - 4`, `p - 8` is squarefree. -/
def IsCompleteFailure (p : ℕ) : Prop :=
  p.Prime ∧ p ≡ 7 [MOD 36] ∧
    ¬ Squarefree (p - 1) ∧ ¬ Squarefree (p - 2) ∧
    ¬ Squarefree (p - 4) ∧ ¬ Squarefree (p - 8)

/-- Definitional equality for `IsCompleteFailure`. -/
theorem isCompleteFailure_def (p : ℕ) :
    IsCompleteFailure p =
      (p.Prime ∧ p ≡ 7 [MOD 36] ∧
        ¬ Squarefree (p - 1) ∧ ¬ Squarefree (p - 2) ∧
        ¬ Squarefree (p - 4) ∧ ¬ Squarefree (p - 8)) :=
  rfl

/-- Unfolding equivalence for `IsCompleteFailure`. -/
@[simp, grind =]
theorem isCompleteFailure_iff {p : ℕ} :
    IsCompleteFailure p ↔
      p.Prime ∧ p ≡ 7 [MOD 36] ∧
        ¬ Squarefree (p - 1) ∧ ¬ Squarefree (p - 2) ∧
        ¬ Squarefree (p - 4) ∧ ¬ Squarefree (p - 8) :=
  Iff.rfl

/-- Decidability of `IsCompleteFailure`. -/
instance instDecidablePredIsCompleteFailure : DecidablePred IsCompleteFailure :=
  fun p ↦ inferInstanceAs (Decidable (p.Prime ∧ p ≡ 7 [MOD 36] ∧
    ¬ Squarefree (p - 1) ∧ ¬ Squarefree (p - 2) ∧
    ¬ Squarefree (p - 4) ∧ ¬ Squarefree (p - 8)))

/-- A complete failure is prime. -/
theorem IsCompleteFailure.prime {p : ℕ} (hp : IsCompleteFailure p) : p.Prime :=
  hp.1

/-- A complete failure satisfies `p ≡ 7 [MOD 36]`. -/
theorem IsCompleteFailure.modEq {p : ℕ} (hp : IsCompleteFailure p) : p ≡ 7 [MOD 36] :=
  hp.2.1

/-- The prime `7` is not a complete failure (since `7 - 1 = 6` is squarefree). -/
theorem not_isCompleteFailure_seven : ¬ IsCompleteFailure 7 := by
  rintro ⟨_, _, h1, _, _, _⟩
  exact h1 squarefree_six_nat

/-- Every complete failure satisfies `7 < p`. -/
theorem seven_lt_of_isCompleteFailure {p : ℕ} (hp : IsCompleteFailure p) : 7 < p := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp.modEq
  rcases eq_or_ne k 0 with rfl | hk0
  · exact False.elim (not_isCompleteFailure_seven hp)
  · omega

/-- Every complete failure satisfies `43 ≤ p`. -/
theorem forty_three_le_of_isCompleteFailure {p : ℕ} (hp : IsCompleteFailure p) : 43 ≤ p := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp.modEq
  rcases eq_or_ne k 0 with rfl | hk0
  · exact False.elim (not_isCompleteFailure_seven hp)
  · omega

/-- Linear-form characterization of `IsCompleteFailure`: a prime `p ≡ 7 [MOD 36]` is a complete
failure if and only if all four of `xCoord p`, `6 * xCoord p - 1`, `2 * xCoord p - 1`, and
`6 * xCoord p - 7` are non-squarefree. -/
theorem isCompleteFailure_iff_forms {p : ℕ} (hp : p.Prime) (hp36 : p ≡ 7 [MOD 36]) :
    IsCompleteFailure p ↔
      ¬ Squarefree (xCoord p) ∧ ¬ Squarefree (6 * xCoord p - 1) ∧
        ¬ Squarefree (2 * xCoord p - 1) ∧ ¬ Squarefree (6 * xCoord p - 7) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp36
  rcases eq_or_ne k 0 with rfl | hk0
  · constructor
    · intro h
      exact False.elim (not_isCompleteFailure_seven (by simpa using h))
    · rintro ⟨h1, _⟩
      exact False.elim (h1 (by simp [xCoord_def]))
  · have hp8 : 8 < 36 * k + 7 := by omega
    rw [isCompleteFailure_iff, squarefree_sub_one_iff hp36, squarefree_sub_two_iff hp36,
      squarefree_sub_four_iff hp36, squarefree_sub_eight_iff hp36 hp8]
    simp [hp, hp36]

/-- Representation characterization of `IsCompleteFailure`: a prime `p ≡ 7 [MOD 36]` is a
complete failure if and only if no `a ≤ 3` gives a positive squarefree remainder `p - 2 ^ a`. -/
theorem isCompleteFailure_iff_no_le_three {p : ℕ} (hp : p.Prime) (hp36 : p ≡ 7 [MOD 36]) :
    IsCompleteFailure p ↔ ¬ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a) := by
  rw [isCompleteFailure_iff_forms hp hp36, exists_le_three_squarefree_sub_iff hp36]
  tauto

/-! ### 6. Excluded Exponents -/

/-- An exponent `a : ℕ` is *admissible* for `p ≡ 7 [MOD 36]` if `a % 6 ≠ 4`. -/
def IsAdmissibleExponent (a : ℕ) : Prop :=
  a % 6 ≠ 4

/-- Definitional equality for `IsAdmissibleExponent`. -/
theorem isAdmissibleExponent_def (a : ℕ) : IsAdmissibleExponent a = (a % 6 ≠ 4) :=
  rfl

/-- Unfolding equivalence for `IsAdmissibleExponent`. -/
@[simp, grind =]
theorem isAdmissibleExponent_iff {a : ℕ} : IsAdmissibleExponent a ↔ a % 6 ≠ 4 :=
  Iff.rfl

instance : DecidablePred IsAdmissibleExponent :=
  fun a ↦ inferInstanceAs (Decidable (a % 6 ≠ 4))

private lemma two_pow_mod_nine (a : ℕ) :
    ((2 : ℤ) ^ a) % 9 = ((2 : ℤ) ^ (a % 6)) % 9 := by
  have hshift : ∀ k r : ℕ, ((2 : ℤ) ^ (6 * k + r)) % 9 = ((2 : ℤ) ^ r) % 9 := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : (2 : ℤ) ^ (6 * (k + 1) + r) =
          (2 : ℤ) ^ (6 * k + r) + 9 * (7 * (2 : ℤ) ^ (6 * k + r)) := by
        rw [show 6 * (k + 1) + r = (6 * k + r) + 6 by ring, pow_add]
        norm_num
        ring
      rw [hpow]
      omega
  have hdecomp := hshift (a / 6) (a % 6)
  rwa [Nat.div_add_mod a 6] at hdecomp

/-- Over `ℤ`, for any `p ≡ 7 [ZMOD 36]` and `a : ℕ`, `9 ∣ p - 2 ^ a` if and only if
`a % 6 = 4`. -/
theorem int_nine_dvd_sub_two_pow_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) (a : ℕ) :
    (9 : ℤ) ∣ p - (2 : ℤ) ^ a ↔ a % 6 = 4 := by
  have hp9 : p % 9 = 7 := by
    have h := (int_modEq_36_iff.mp hp).2
    rw [Int.ModEq] at h
    omega
  rw [Int.dvd_iff_emod_eq_zero]
  have hmod : (p - (2 : ℤ) ^ a) % 9 = (7 - (2 : ℤ) ^ (a % 6)) % 9 := by
    have h2 := two_pow_mod_nine a
    omega
  rw [hmod]
  have hlt : a % 6 < 6 := Nat.mod_lt a (by norm_num)
  interval_cases h : a % 6 <;> norm_num

/-- Over `ℕ`, for any `p ≡ 7 [MOD 36]` and `a : ℕ` with `2 ^ a ≤ p`, `9 ∣ p - 2 ^ a` if and
only if `a % 6 = 4`. -/
theorem nat_nine_dvd_sub_two_pow_iff {p a : ℕ} (hp : p ≡ 7 [MOD 36]) (ha : 2 ^ a ≤ p) :
    9 ∣ p - 2 ^ a ↔ a % 6 = 4 := by
  have hpZ : (p : ℤ) ≡ 7 [ZMOD 36] := Int.natCast_modEq_iff.mpr hp
  have hsub : ((p - 2 ^ a : ℕ) : ℤ) = (p : ℤ) - (2 : ℤ) ^ a := by
    rw [Int.ofNat_sub ha]
    push_cast
    rfl
  have hdvd : (9 ∣ p - 2 ^ a) ↔ ((9 : ℤ) ∣ (p : ℤ) - (2 : ℤ) ^ a) := by
    rw [← hsub]
    exact (Int.natCast_dvd_natCast (m := 9) (n := p - 2 ^ a)).symm
  exact hdvd.trans (int_nine_dvd_sub_two_pow_iff hpZ a)

/-- Over `ℤ`, for any `p ≡ 7 [ZMOD 36]` and `a : ℕ`, `9 ∣ p - 2 ^ a` if and only if `a` is
not admissible. -/
theorem int_nine_dvd_sub_two_pow_iff_not_admissible {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) (a : ℕ) :
    (9 : ℤ) ∣ p - (2 : ℤ) ^ a ↔ ¬ IsAdmissibleExponent a := by
  rw [int_nine_dvd_sub_two_pow_iff hp a, isAdmissibleExponent_iff, not_not]

/-- Over `ℕ`, for any `p ≡ 7 [MOD 36]` and `a : ℕ` with `2 ^ a ≤ p`, `9 ∣ p - 2 ^ a` if and
only if `a` is not admissible. -/
theorem nat_nine_dvd_sub_two_pow_iff_not_admissible {p a : ℕ} (hp : p ≡ 7 [MOD 36])
    (ha : 2 ^ a ≤ p) :
    9 ∣ p - 2 ^ a ↔ ¬ IsAdmissibleExponent a := by
  rw [nat_nine_dvd_sub_two_pow_iff hp ha, isAdmissibleExponent_iff, not_not]

/-- Over `ℕ`, for `p = 36 * k + 7`, we have `p - 16 = 9 * (4 * k - 1)`. -/
theorem nat_sub_sixteen_eq_of_eq {p k : ℕ} (hp : p = 36 * k + 7) :
    p - 16 = 9 * (4 * k - 1) := by
  omega

/-- Over `ℤ`, for `p = 36 * k + 7`, we have `p - 16 = 9 * (4 * k - 1)`. -/
theorem int_sub_sixteen_eq_of_eq {p k : ℤ} (hp : p = 36 * k + 7) :
    p - 16 = 9 * (4 * k - 1) := by
  subst hp
  ring

/-- For any `p ≡ 7 [MOD 36]`, `p = 36 * k + 7` and `p - 16 = 9 * (4 * k - 1)` for some `k : ℕ`. -/
theorem exists_eq_36_mul_add_7_and_sub_sixteen {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    ∃ k : ℕ, p = 36 * k + 7 ∧ p - 16 = 9 * (4 * k - 1) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact ⟨k, rfl, nat_sub_sixteen_eq_of_eq rfl⟩

/-- For any `p ≡ 7 [MOD 36]`, `p - 16` is never squarefree (being divisible by `9`). -/
theorem not_squarefree_sub_sixteen {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    ¬ Squarefree (p - 16) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  have h9 : 9 ∣ (36 * k + 7) - 16 := by
    rw [nat_sub_sixteen_eq_of_eq rfl]
    exact dvd_mul_right 9 _
  intro hsq
  have h33 : 3 * 3 ∣ (36 * k + 7) - 16 := by simpa using h9
  have hu : IsUnit 3 := hsq 3 h33
  rw [Nat.isUnit_iff] at hu
  omega

/-- Over `ℤ`, for any `p ≡ 7 [ZMOD 36]`, `p - 16` is never squarefree. -/
theorem int_not_squarefree_sub_sixteen {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    ¬ Squarefree (p - 16) := by
  have h9 : (9 : ℤ) ∣ p - 16 := by
    simpa using (int_nine_dvd_sub_two_pow_iff hp 4).mpr (by decide)
  intro hsq
  have h33 : (3 : ℤ) * 3 ∣ p - 16 := by simpa using h9
  have hu : IsUnit (3 : ℤ) := hsq 3 h33
  rw [Int.isUnit_iff] at hu
  omega

/-- Over `ℤ`, for any `p ≡ 7 [ZMOD 36]` and any `a : ℕ`, `4` never divides `p - 2 ^ a`. -/
theorem int_not_four_dvd_sub_two_pow {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) (a : ℕ) :
    ¬ (4 : ℤ) ∣ p - (2 : ℤ) ^ a := by
  have hp4 : p % 4 = 3 := by
    have h := (int_modEq_36_iff.mp hp).1
    rw [Int.ModEq] at h
    omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases a with _ | _ | a
  · norm_num
    omega
  · norm_num
    omega
  · have hpow : (2 : ℤ) ^ (a + 2) = 4 * (2 : ℤ) ^ a := by
      rw [pow_add]
      ring
    rw [hpow]
    omega

/-- Over `ℕ`, for any `p ≡ 7 [MOD 36]` and any `a : ℕ` with `2 ^ a < p`, `4` never divides
`p - 2 ^ a`. -/
theorem nat_not_four_dvd_sub_two_pow {p a : ℕ} (hp : p ≡ 7 [MOD 36]) (ha : 2 ^ a < p) :
    ¬ 4 ∣ p - 2 ^ a := by
  have hpZ : (p : ℤ) ≡ 7 [ZMOD 36] := Int.natCast_modEq_iff.mpr hp
  have hsub : ((p - 2 ^ a : ℕ) : ℤ) = (p : ℤ) - (2 : ℤ) ^ a := by
    rw [Int.ofNat_sub ha.le]
    push_cast
    rfl
  intro hdvd
  have hdvdZ : (4 : ℤ) ∣ (p : ℤ) - (2 : ℤ) ^ a := by
    rw [← hsub]
    exact Int.natCast_dvd_natCast.mpr hdvd
  exact int_not_four_dvd_sub_two_pow hpZ a hdvdZ

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]` and an admissible exponent `a`, every prime `q` whose square
divides `p - 2 ^ a` satisfies `5 ≤ q`. -/
theorem five_le_prime_of_sq_dvd_int_sub_two_pow {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) {a q : ℕ}
    (ha : IsAdmissibleExponent a) (hq : q.Prime) (hdvd : (q : ℤ) ^ 2 ∣ p - (2 : ℤ) ^ a) :
    5 ≤ q := by
  by_contra hlt
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q
  · have h4 : (4 : ℤ) ∣ p - (2 : ℤ) ^ a := by simpa using hdvd
    exact int_not_four_dvd_sub_two_pow hp a h4
  · have h9 : (9 : ℤ) ∣ p - (2 : ℤ) ^ a := by simpa using hdvd
    exact ha ((int_nine_dvd_sub_two_pow_iff hp a).mp h9)
  · exact (by decide : ¬ Nat.Prime 4) hq

/-- Over `ℕ`, for `p ≡ 7 [MOD 36]`, an admissible exponent `a` with `2 ^ a < p`, and a prime `q`
whose square divides `p - 2 ^ a`, we have `5 ≤ q`. -/
theorem five_le_prime_of_sq_dvd_nat_sub_two_pow {p a q : ℕ} (hp : p ≡ 7 [MOD 36])
    (hlt : 2 ^ a < p) (ha : IsAdmissibleExponent a) (hq : q.Prime) (hdvd : q ^ 2 ∣ p - 2 ^ a) :
    5 ≤ q := by
  have hpZ : (p : ℤ) ≡ 7 [ZMOD 36] := Int.natCast_modEq_iff.mpr hp
  have hsub : ((p - 2 ^ a : ℕ) : ℤ) = (p : ℤ) - (2 : ℤ) ^ a := by
    rw [Int.ofNat_sub hlt.le]
    push_cast
    rfl
  have hdvdZ : (q : ℤ) ^ 2 ∣ (p : ℤ) - (2 : ℤ) ^ a := by
    rw [← hsub]
    have hcast : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by push_cast; rfl
    rw [← hcast]
    exact Int.natCast_dvd_natCast.mpr hdvd
  exact five_le_prime_of_sq_dvd_int_sub_two_pow hpZ ha hq hdvdZ

/-- Over `ℕ`, if `p ≡ 7 [MOD 36]` and `a` is an admissible exponent with `2 ^ a < p` such that
`p - 2 ^ a` is not squarefree, then some prime `q ≥ 5` satisfies `q ^ 2 ∣ p - 2 ^ a`. -/
theorem exists_prime_five_le_sq_dvd_of_not_squarefree_nat {p a : ℕ} (hp : p ≡ 7 [MOD 36])
    (hlt : 2 ^ a < p) (ha : IsAdmissibleExponent a) (hnsq : ¬ Squarefree (p - 2 ^ a)) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ^ 2 ∣ p - 2 ^ a := by
  obtain ⟨q, hq, hdvd⟩ := not_squarefree_iff_exists_prime_sq_dvd.mp hnsq
  exact ⟨q, hq, five_le_prime_of_sq_dvd_nat_sub_two_pow hp hlt ha hq hdvd, hdvd⟩

/-- Over `ℤ`, if `p ≡ 7 [ZMOD 36]` and `a` is an admissible exponent such that `p - 2 ^ a` is not
squarefree, then some prime `q ≥ 5` satisfies `(q : ℤ) ^ 2 ∣ p - 2 ^ a`. -/
theorem exists_prime_five_le_sq_dvd_of_not_squarefree_int {p : ℤ} (hp : p ≡ 7 [ZMOD 36])
    {a : ℕ} (ha : IsAdmissibleExponent a) (hnsq : ¬ Squarefree (p - (2 : ℤ) ^ a)) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ (q : ℤ) ^ 2 ∣ p - (2 : ℤ) ^ a := by
  obtain ⟨q, hq, hdvd⟩ := int_not_squarefree_iff_exists_prime_sq_dvd.mp hnsq
  exact ⟨q, hq, five_le_prime_of_sq_dvd_int_sub_two_pow hp ha hq hdvd, hdvd⟩

end Papers.arxiv_2610_07214
