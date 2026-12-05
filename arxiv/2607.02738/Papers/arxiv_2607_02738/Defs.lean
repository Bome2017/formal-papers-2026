module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.CarmichaelNumber

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime

/-!
# `(a, a)`-Carmichael Numbers, Korselt's Criterion, and Shifted Prime-Factor GCDs

This module formalizes the foundational definitions, Korselt-type characterizations, counting
functions, unconditional degenerate-shift asymptotics, and concrete intended-domain benchmarks from
the Abstract and Sections 1–2 of Thomas Wright, *"$(a,a)$-Carmichael numbers and greatest common
divisors of $p-a$"* (`arXiv:2607.02738v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_02738.IsAACarmichael` and `Papers.arxiv_2607_02738.IsABCarmichael`:
  predicates for `(a, a)`-Carmichael and `(a, b)`-Carmichael numbers, i.e. composite squarefree
  integers `n > 1` such that `(p : ℤ) - a ∣ (n : ℤ) - a` (respectively `(p : ℤ) - a ∣ (n : ℤ) - b`)
  for every prime `p ∣ n`, with decidability instance `instDecidablePredIsAACarmichael` and
  constructor `isAACarmichael_of_squarefree_two_le_card`.
- `Papers.arxiv_2607_02738.isAACarmichael_one_iff_isCarmichael`,
  `Papers.arxiv_2607_02738.fermatCongruence_iff_isCarmichael`, and
  `Papers.arxiv_2607_02738.korselt_criterion`: equivalence of `(1, 1)`-Carmichael numbers,
  `Nat.IsCarmichael`, Korselt's divisibility criterion, and universal Fermat congruence
  `∀ b : ℤ, b ^ n ≡ b [ZMOD (n : ℤ)]` for composite `n > 1`.
- `Papers.arxiv_2607_02738.shiftedPrimeGcd`: the shifted prime-factor greatest common divisor
  `K = GCD[p₁ - a, ..., pₘ - a]`, together with `IsAACarmichael.shiftedPrimeGcd_pos`,
  `shiftedPrimeGcd_eq_iff`, and `shiftedPrimeGcd_eq_of_dvd_of_exists_gcd_eq`.
- `Papers.arxiv_2607_02738.classicalCarmichaelCount`,
  `Papers.arxiv_2607_02738.carmichaelCount`, `Papers.arxiv_2607_02738.fixedGcdCarmichaelCount`,
  `Papers.arxiv_2607_02738.OppositeParity`, and `Papers.arxiv_2607_02738.iterLogRatio`:
  counting functions `C(X)`, `C(X, a)`, and `C_ν(X, a)`, opposite-parity condition on `(a, ν)`, and
  the iterated-logarithm exponent ratio `log log log log X / log log log X`.
- `Papers.arxiv_2607_02738.HeathBrownWeakBoundAt`,
  `Papers.arxiv_2607_02738.heathBrownWeakBoundAt_iff_nat`, and
  `Papers.arxiv_2607_02738.heathBrownLeastPrimeAPConjecture_iff_exists_weakBoundAt`:
  finite-threshold integer-residue formulation of Conjecture 2 and its exact
  equivalence with `Nat.HeathBrownLeastPrimeAPConjecture`.
- `Papers.arxiv_2607_02738.eq_one_of_isCoprime_zero_left`,
  `Papers.arxiv_2607_02738.isAACarmichael_zero_two_mul_prime`,
  `Papers.arxiv_2607_02738.shiftedPrimeGcd_zero_two_mul_prime`, and
  `Papers.arxiv_2607_02738.fixedGcdCarmichaelCount_zero_lower_bound`: unconditional proof under
  standard Lean axioms of the asymptotic lower bound in the degenerate shift case `a = 0` via the
  family `n = 2p` for odd primes `p` and Chebyshev's prime counting lower bound.
- `Papers.arxiv_2607_02738.isAACarmichael_one_561`,
  `Papers.arxiv_2607_02738.isAACarmichael_neg_one_399`,
  `Papers.arxiv_2607_02738.isAACarmichael_neg_three_165`, and
  `Papers.arxiv_2607_02738.isAACarmichael_two_1595`: concrete non-degenerate intended-domain
  witnesses covering positive, negative, odd, and even shifts `a` with coprime opposite-parity `ν`.

## Source correspondence

- Abstract & Section 1 (`aa_carm_with_fixed_GCD_7_final_copy.tex`,
  lines 75–189): `(a, a)`-Carmichael numbers (making the standing composite condition `1 < n` and
  `¬ n.Prime` from Korselt's criterion and Pomerance's `C(X, 1)` bound explicit), Korselt's
  criterion, `K = GCD[p₁ - a, ..., pₘ - a]`, counting functions `C(X, a)` and `C_ν(X, a)`,
  opposite-parity condition, and iterated-logarithm exponent ratio.
- Section 2 (`aa_carm_with_fixed_GCD_7_final_copy.tex`, lines 222–254): Korselt-based construction
  principles for `(a, a)`-Carmichael numbers with fixed shifted prime-factor GCD.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_02738

/-! ### `(a, a)`-Carmichael Numbers and Korselt's Criterion -/

/-- An `(a, a)`-Carmichael number is a composite squarefree natural number `n > 1` such that
`(p : ℤ) - a ∣ (n : ℤ) - a` for every prime divisor `p` of `n`. -/
def IsAACarmichael (a : ℤ) (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) - a ∣ (n : ℤ) - a

/-- Unfolded definition of `IsAACarmichael`. -/
theorem isAACarmichael_def (a : ℤ) (n : ℕ) :
    IsAACarmichael a n =
      (1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) - a ∣ (n : ℤ) - a) :=
  by rfl

/-- Logical equivalence unfolding `IsAACarmichael`. -/
@[simp, grind =]
theorem isAACarmichael_iff {a : ℤ} {n : ℕ} :
    IsAACarmichael a n ↔
      1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) - a ∣ (n : ℤ) - a :=
  by rfl

/-- `0` is not an `(a, a)`-Carmichael number for any integer shift `a`. -/
theorem not_isAACarmichael_zero (a : ℤ) : ¬ IsAACarmichael a 0 := by
  intro h
  exact Nat.not_lt_zero _ h.1

/-- `1` is not an `(a, a)`-Carmichael number for any integer shift `a`. -/
theorem not_isAACarmichael_one (a : ℤ) : ¬ IsAACarmichael a 1 := by
  intro h
  exact lt_irrefl 1 h.1

/-- No prime number is an `(a, a)`-Carmichael number. -/
theorem Prime.not_isAACarmichael {a : ℤ} {n : ℕ} (hn : n.Prime) : ¬ IsAACarmichael a n :=
  fun h ↦ h.2.1 hn

/-- Every `(a, a)`-Carmichael number satisfies `1 < n`. -/
theorem IsAACarmichael.one_lt {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) : 1 < n :=
  h.1

/-- Every `(a, a)`-Carmichael number satisfies `2 < n`, since `2` is prime. -/
theorem IsAACarmichael.two_lt {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) : 2 < n := by
  have h1 : 1 < n := h.1
  have h2 : n ≠ 2 := fun hn2 ↦ h.2.1 (hn2 ▸ Nat.prime_two)
  omega

/-- Every `(a, a)`-Carmichael number is nonzero. -/
theorem IsAACarmichael.ne_zero {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) : n ≠ 0 :=
  Nat.ne_of_gt (Nat.zero_lt_of_lt h.1)

/-- Every `(a, a)`-Carmichael number is composite (not prime). -/
theorem IsAACarmichael.not_prime {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) : ¬ n.Prime :=
  h.2.1

/-- Every `(a, a)`-Carmichael number is squarefree. -/
theorem IsAACarmichael.squarefree {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) : Squarefree n :=
  h.2.2.1

/-- Korselt divisibility property `(p : ℤ) - a ∣ (n : ℤ) - a` for prime divisors of an
`(a, a)`-Carmichael number. -/
theorem IsAACarmichael.prime_sub_dvd {a : ℤ} {n p : ℕ} (h : IsAACarmichael a n)
    (hp : p.Prime) (hpn : p ∣ n) : (p : ℤ) - a ∣ (n : ℤ) - a :=
  h.2.2.2 p hp hpn

/-- Every `(a, a)`-Carmichael number has at least two distinct prime factors. -/
theorem IsAACarmichael.two_le_card_primeFactors {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) :
    2 ≤ n.primeFactors.card := by
  have h0 : n.primeFactors.card ≠ 0 := by
    intro hc
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hc
    rcases hc with rfl | rfl
    · exact not_isAACarmichael_zero a h
    · exact not_isAACarmichael_one a h
  have h1 : n.primeFactors.card ≠ 1 := by
    intro hc
    have hpp : IsPrimePow n := isPrimePow_iff_card_primeFactors_eq_one.mpr hc
    exact h.not_prime (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨h.squarefree, hpp⟩)
  omega

/-- The set of prime factors of an `(a, a)`-Carmichael number is nonempty. -/
theorem IsAACarmichael.primeFactors_nonempty {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) :
    n.primeFactors.Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le (by norm_num) h.two_le_card_primeFactors)

/-- Every prime divisor `p` of an `(a, a)`-Carmichael number `n` is strictly smaller than `n`, and
therefore differs from the shift `a` (`(p : ℤ) ≠ a` and `(p : ℤ) - a ≠ 0`). -/
theorem IsAACarmichael.prime_ne_shift {a : ℤ} {n p : ℕ} (h : IsAACarmichael a n)
    (hp : p.Prime) (hpn : p ∣ n) : (p : ℤ) ≠ a ∧ (p : ℤ) - a ≠ 0 := by
  have hlt : p < n := by
    have hle : p ≤ n := Nat.le_of_dvd (Nat.zero_lt_of_lt h.one_lt) hpn
    have hne : p ≠ n := fun heq ↦ h.not_prime (heq ▸ hp)
    omega
  have hne_a : (p : ℤ) ≠ a := by
    intro hpa
    have hdvd : (p : ℤ) - a ∣ (n : ℤ) - a := h.prime_sub_dvd hp hpn
    rw [hpa, sub_self, zero_dvd_iff, sub_eq_zero] at hdvd
    have hnp : n = p := by exact_mod_cast hdvd.trans hpa.symm
    omega
  exact ⟨hne_a, sub_ne_zero.mpr hne_a⟩

/-- Shifted prime factor `(p : ℤ) - a` is nonzero for every prime divisor `p` of an
`(a, a)`-Carmichael number `n`. -/
theorem IsAACarmichael.prime_sub_ne_zero {a : ℤ} {n p : ℕ} (h : IsAACarmichael a n)
    (hp : p.Prime) (hpn : p ∣ n) : (p : ℤ) - a ≠ 0 :=
  (h.prime_ne_shift hp hpn).2

/-- Characterization of `IsAACarmichael` in terms of `primeFactorsList.Nodup` and `primeFactors`,
used to synthesize decidability. -/
theorem isAACarmichael_iff_primeFactors {a : ℤ} {n : ℕ} :
    IsAACarmichael a n ↔
      1 < n ∧ ¬ n.Prime ∧ n.primeFactorsList.Nodup ∧
        ∀ p ∈ n.primeFactors, (p : ℤ) - a ∣ (n : ℤ) - a := by
  rw [isAACarmichael_iff]
  refine and_congr_right fun hn1 ↦ and_congr_right fun _ ↦ ?_
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hn1)
  rw [← Nat.squarefree_iff_nodup_primeFactorsList hn0]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp hpn ↦ ?_⟩
  · obtain ⟨hp_prime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp_prime hpn
  · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)

/-- Computable decidability instance for `IsAACarmichael a`. -/
instance instDecidablePredIsAACarmichael (a : ℤ) : DecidablePred (IsAACarmichael a) :=
  fun _ ↦ decidable_of_iff _ isAACarmichael_iff_primeFactors.symm

/-- Constructor for `IsAACarmichael` from squarefreeness, at least two prime factors, and the
shifted divisibility condition on `n.primeFactors`. -/
theorem isAACarmichael_of_squarefree_two_le_card {a : ℤ} {n : ℕ}
    (hsq : Squarefree n) (hcard : 2 ≤ n.primeFactors.card)
    (hdvd : ∀ p ∈ n.primeFactors, (p : ℤ) - a ∣ (n : ℤ) - a) :
    IsAACarmichael a n := by
  have hn1 : 1 < n := by
    by_contra hle
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> simp at hcard
  have hnp : ¬ n.Prime := by
    intro hp
    rw [hp.primeFactors, Finset.card_singleton] at hcard
    omega
  refine ⟨hn1, hnp, hsq, fun p hp hpn ↦ hdvd p ?_⟩
  exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩

/-- `(1, 1)`-Carmichael numbers coincide with classical Carmichael numbers (`Nat.IsCarmichael`). -/
theorem isAACarmichael_one_iff_isCarmichael {n : ℕ} :
    IsAACarmichael 1 n ↔ n.IsCarmichael := by
  rw [isAACarmichael_iff, Nat.isCarmichael_iff_korselt]
  constructor
  · rintro ⟨hn1, hnp, hsq, hdvd⟩
    have hn2 : 2 < n := by
      have hne2 : n ≠ 2 := fun h2 ↦ hnp (h2 ▸ Nat.prime_two)
      omega
    refine ⟨hn2, hnp, hsq, fun p hp hpn ↦ ?_⟩
    have hz : ((p - 1 : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact hdvd p hp hpn
    exact Int.ofNat_dvd.mp hz
  · rintro ⟨hn2, hnp, hsq, hdvd⟩
    refine ⟨by omega, hnp, hsq, fun p hp hpn ↦ ?_⟩
    have hz : ((p - 1 : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr (hdvd p hp hpn)
    rwa [Nat.cast_sub hp.one_le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hz

/-- For a composite integer `n > 1`, the universal Fermat congruence
`∀ b : ℤ, b ^ n ≡ b [ZMOD (n : ℤ)]` holds if and only if `n` is a Carmichael number. -/
theorem fermatCongruence_iff_isCarmichael {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    (∀ b : ℤ, b ^ n ≡ b [ZMOD (n : ℤ)]) ↔ n.IsCarmichael := by
  have hn2 : 2 < n := by
    have hne2 : n ≠ 2 := fun h2 ↦ hnp (h2 ▸ Nat.prime_two)
    omega
  constructor
  · intro hcong
    refine ⟨hn2, hnp, fun b hb ↦ ?_⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hb
      omega
    rw [Nat.probablePrime_iff_zmod_one n hb0]
    have hzb : ((b : ℤ) ^ n : ℤ) ≡ (b : ℤ) [ZMOD (n : ℤ)] := hcong b
    rw [← ZMod.intCast_eq_intCast_iff] at hzb
    push_cast at hzb
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime b hb
    have hu_val : (u : ZMod n) = (b : ZMod n) := ZMod.coe_unitOfCoprime b hb
    have hu_pow : u ^ (n - 1) * u = 1 * u := by
      ext
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, one_mul, hu_val,
        ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact hzb
    have hu1 : u ^ (n - 1) = 1 := mul_right_cancel hu_pow
    simpa [hu_val] using congrArg Units.val hu1
  · intro hcarm b
    rw [Int.modEq_iff_dvd]
    have hn0 : n ≠ 0 := by omega
    have hprod : (∏ p ∈ n.primeFactors, (p : ℤ)) = (n : ℤ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hcarm.squarefree]
    rw [← hprod]
    refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦ ?_
    · intro p hp q hq hpq
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hcop : Nat.gcd p q = 1 := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
      refine ⟨Nat.gcdA p q, Nat.gcdB p q, ?_⟩
      have hab := Nat.gcd_eq_gcd_ab p q
      rw [hcop, Nat.cast_one] at hab
      linarith
    · obtain ⟨hp_prime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨k, hk⟩ := hcarm.prime_sub_one_dvd hp_prime hpn
      have hn_eq : n = (p - 1) * k + 1 := by omega
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, sub_eq_zero]
      symm
      set x : ZMod p := (b : ZMod p)
      by_cases hx : x = 0
      · rw [hx, zero_pow hn0]
      · have : Fact p.Prime := ⟨hp_prime⟩
        rw [hn_eq, pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

/-- **Korselt's Criterion**: a composite integer `n > 1` satisfies `b ^ n ≡ b (mod n)` for every
integer `b` if and only if `n` is squarefree and `p - 1 ∣ n - 1` for every prime `p ∣ n`. -/
theorem korselt_criterion {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    (∀ b : ℤ, b ^ n ≡ b [ZMOD (n : ℤ)]) ↔
      Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  have hn2 : 2 < n := by
    have hne2 : n ≠ 2 := fun h2 ↦ hnp (h2 ▸ Nat.prime_two)
    omega
  rw [fermatCongruence_iff_isCarmichael hn hnp, Nat.isCarmichael_iff_korselt]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hn2, hnp, h⟩⟩

/-! ### Shifted Prime-Factor GCD `K = GCD[p₁ - a, ..., pₘ - a]` -/

/-- For an integer shift `a` and natural number `n`, `shiftedPrimeGcd a n` is the greatest common
divisor `K = GCD[p₁ - a, ..., pₘ - a]` over all prime factors `p` of `n` (totalized to `0` when `n`
has no prime factors). -/
def shiftedPrimeGcd (a : ℤ) (n : ℕ) : ℕ :=
  n.primeFactors.gcd fun p ↦ ((p : ℤ) - a).natAbs

/-- Unfolded definition of `shiftedPrimeGcd`. -/
theorem shiftedPrimeGcd_def (a : ℤ) (n : ℕ) :
    shiftedPrimeGcd a n = n.primeFactors.gcd fun p ↦ ((p : ℤ) - a).natAbs :=
  by rfl

/-- A natural number `d` divides `shiftedPrimeGcd a n` if and only if `(d : ℤ) ∣ (p : ℤ) - a` for
every `p ∈ n.primeFactors`. -/
theorem dvd_shiftedPrimeGcd_iff {d : ℕ} {a : ℤ} {n : ℕ} :
    d ∣ shiftedPrimeGcd a n ↔ ∀ p ∈ n.primeFactors, (d : ℤ) ∣ (p : ℤ) - a := by
  rw [shiftedPrimeGcd_def, Finset.dvd_gcd_iff]
  refine forall₂_congr fun p _ ↦ ?_
  exact Int.ofNat_dvd_left.symm

/-- `shiftedPrimeGcd a n` divides `|p - a|` for every `p ∈ n.primeFactors`. -/
theorem shiftedPrimeGcd_dvd_natAbs_sub {a : ℤ} {n p : ℕ} (hp : p ∈ n.primeFactors) :
    shiftedPrimeGcd a n ∣ ((p : ℤ) - a).natAbs :=
  Finset.gcd_dvd hp

/-- `shiftedPrimeGcd a n` divides `|p - a|` for every prime divisor `p` of a nonzero `n`. -/
theorem shiftedPrimeGcd_dvd_natAbs_sub_of_prime_dvd {a : ℤ} {n p : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    shiftedPrimeGcd a n ∣ ((p : ℤ) - a).natAbs :=
  shiftedPrimeGcd_dvd_natAbs_sub (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

/-- `(shiftedPrimeGcd a n : ℤ)` divides `(p : ℤ) - a` for every `p ∈ n.primeFactors`. -/
theorem intCast_shiftedPrimeGcd_dvd_sub {a : ℤ} {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (shiftedPrimeGcd a n : ℤ) ∣ (p : ℤ) - a :=
  Int.ofNat_dvd_left.mpr (shiftedPrimeGcd_dvd_natAbs_sub hp)

/-- `(shiftedPrimeGcd a n : ℤ)` divides `(p : ℤ) - a` for every prime divisor `p` of a nonzero
`n`. -/
theorem intCast_shiftedPrimeGcd_dvd_sub_of_prime_dvd {a : ℤ} {n p : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    (shiftedPrimeGcd a n : ℤ) ∣ (p : ℤ) - a :=
  intCast_shiftedPrimeGcd_dvd_sub (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

/-- For every `(a, a)`-Carmichael number `n`, the shifted prime-factor GCD `shiftedPrimeGcd a n` is
strictly positive. -/
theorem IsAACarmichael.shiftedPrimeGcd_pos {a : ℤ} {n : ℕ} (h : IsAACarmichael a n) :
    0 < shiftedPrimeGcd a n := by
  obtain ⟨p, hp⟩ := h.primeFactors_nonempty
  obtain ⟨hp_prime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  have hne : shiftedPrimeGcd a n ≠ 0 := by
    rw [shiftedPrimeGcd_def, Finset.gcd_ne_zero_iff]
    exact ⟨p, hp, Int.natAbs_ne_zero.mpr (h.prime_sub_ne_zero hp_prime hpn)⟩
  exact Nat.pos_of_ne_zero hne

/-- Universal divisibility characterization of `shiftedPrimeGcd a n = ν`. -/
theorem shiftedPrimeGcd_eq_iff {a : ℤ} {n ν : ℕ} :
    shiftedPrimeGcd a n = ν ↔
      (∀ p ∈ n.primeFactors, (ν : ℤ) ∣ (p : ℤ) - a) ∧
        ∀ d : ℕ, (∀ p ∈ n.primeFactors, (d : ℤ) ∣ (p : ℤ) - a) → d ∣ ν := by
  constructor
  · rintro rfl
    exact ⟨fun p hp ↦ intCast_shiftedPrimeGcd_dvd_sub hp,
      fun d hd ↦ dvd_shiftedPrimeGcd_iff.mpr hd⟩
  · rintro ⟨hν, hd⟩
    exact Nat.dvd_antisymm
      (hd (shiftedPrimeGcd a n) fun p hp ↦ intCast_shiftedPrimeGcd_dvd_sub hp)
      (dvd_shiftedPrimeGcd_iff.mpr hν)

/-- Two-prime criterion for `shiftedPrimeGcd a n = ν`: if `(ν : ℤ) ∣ (p : ℤ) - a` for every prime
factor `p` of `n` and there exist two prime factors `p₁, p₂` of `n` with
`Int.gcd ((p₁ : ℤ) - a) ((p₂ : ℤ) - a) = ν`, then `shiftedPrimeGcd a n = ν`. -/
theorem shiftedPrimeGcd_eq_of_dvd_of_exists_gcd_eq {a : ℤ} {n ν p₁ p₂ : ℕ}
    (hdvd : ∀ p ∈ n.primeFactors, (ν : ℤ) ∣ (p : ℤ) - a)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hgcd : Int.gcd ((p₁ : ℤ) - a) ((p₂ : ℤ) - a) = ν) :
    shiftedPrimeGcd a n = ν := by
  rw [shiftedPrimeGcd_eq_iff]
  refine ⟨hdvd, fun d hd ↦ ?_⟩
  rw [← hgcd, Int.gcd_def]
  exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp (hd p₁ hp₁)) (Int.ofNat_dvd_left.mp (hd p₂ hp₂))

/-! ### Counting Functions `C(X, a)` & `C_ν(X, a)`, Opposite Parity, and Iterated Log Ratio -/

/-- The counting function `C(X, a)` of `(a, a)`-Carmichael numbers `n ≤ X` (totalized cleanly to
`0` for `X < 1`). -/
noncomputable def carmichaelCount (X : ℝ) (a : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter (IsAACarmichael a)).card

/-- The counting function `C_ν(X, a)` of `(a, a)`-Carmichael numbers `n ≤ X` whose shifted
prime-factor GCD `shiftedPrimeGcd a n` equals `ν` (totalized cleanly to `0` for `X < 1`). -/
noncomputable def fixedGcdCarmichaelCount (ν : ℕ) (X : ℝ) (a : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ IsAACarmichael a n ∧ shiftedPrimeGcd a n = ν).card

/-- Unfolded definition of `carmichaelCount`. -/
theorem carmichaelCount_def (X : ℝ) (a : ℤ) :
    carmichaelCount X a = ((Finset.Icc 1 ⌊X⌋₊).filter (IsAACarmichael a)).card :=
  by rfl

/-- Unfolded definition of `fixedGcdCarmichaelCount`. -/
theorem fixedGcdCarmichaelCount_def (ν : ℕ) (X : ℝ) (a : ℤ) :
    fixedGcdCarmichaelCount ν X a =
      ((Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ IsAACarmichael a n ∧ shiftedPrimeGcd a n = ν).card :=
  by rfl

private lemma mem_icc_floor_iff_of_isAACarmichael {X : ℝ} {a : ℤ} {n : ℕ}
    (hn : IsAACarmichael a n) : n ∈ Finset.Icc 1 ⌊X⌋₊ ↔ (n : ℝ) ≤ X := by
  rw [Finset.mem_Icc]
  have hn1 : 1 ≤ n := le_of_lt hn.one_lt
  constructor
  · rintro ⟨_, hfl⟩
    have hX0 : 0 ≤ X := by
      by_contra hneg
      push Not at hneg
      have h0 : ⌊X⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le hX0)
  · intro hle
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hX0 : 0 ≤ X := by linarith
    exact ⟨hn1, (Nat.le_floor_iff hX0).mpr hle⟩

/-- `carmichaelCount X a = 0` when `X < 1`. -/
theorem carmichaelCount_of_lt_one {X : ℝ} (hX : X < 1) (a : ℤ) :
    carmichaelCount X a = 0 := by
  rw [carmichaelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hacc
  have hle : (n : ℝ) ≤ X := (mem_icc_floor_iff_of_isAACarmichael hacc).mp hn
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hacc.one_lt
  linarith

/-- `fixedGcdCarmichaelCount ν X a = 0` when `X < 1`. -/
theorem fixedGcdCarmichaelCount_of_lt_one {ν : ℕ} {X : ℝ} (hX : X < 1) (a : ℤ) :
    fixedGcdCarmichaelCount ν X a = 0 := by
  rw [fixedGcdCarmichaelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn ⟨hacc, _⟩
  have hle : (n : ℝ) ≤ X := (mem_icc_floor_iff_of_isAACarmichael hacc).mp hn
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hacc.one_lt
  linarith

/-- `carmichaelCount X a` is monotone in `X`. -/
theorem carmichaelCount_mono (a : ℤ) : Monotone fun X : ℝ ↦ carmichaelCount X a := by
  intro X Y hXY
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hXY)))

/-- `fixedGcdCarmichaelCount ν X a` is monotone in `X`. -/
theorem fixedGcdCarmichaelCount_mono (ν : ℕ) (a : ℤ) :
    Monotone fun X : ℝ ↦ fixedGcdCarmichaelCount ν X a := by
  intro X Y hXY
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hXY)))

/-- `fixedGcdCarmichaelCount ν X a` never exceeds the total count `carmichaelCount X a`. -/
theorem fixedGcdCarmichaelCount_le_carmichaelCount (ν : ℕ) (X : ℝ) (a : ℤ) :
    fixedGcdCarmichaelCount ν X a ≤ carmichaelCount X a := by
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1⟩

/-- `fixedGcdCarmichaelCount 0 X a = 0`, because every `(a, a)`-Carmichael number has strictly
positive shifted prime-factor GCD. -/
@[simp, grind =]
theorem fixedGcdCarmichaelCount_zero_eq_zero (X : ℝ) (a : ℤ) :
    fixedGcdCarmichaelCount 0 X a = 0 := by
  rw [fixedGcdCarmichaelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ ⟨hacc, hgcd⟩
  exact absurd hgcd (Nat.ne_of_gt hacc.shiftedPrimeGcd_pos)

/-- Lower-bound principle for `fixedGcdCarmichaelCount`: any finite set `S` of `(a, a)`-Carmichael
numbers `n ≤ X` with `shiftedPrimeGcd a n = ν` has cardinality at most
`fixedGcdCarmichaelCount ν X a`. -/
theorem card_le_fixedGcdCarmichaelCount {S : Finset ℕ} {ν : ℕ} {X : ℝ} {a : ℤ}
    (hS : ∀ n ∈ S, (n : ℝ) ≤ X ∧ IsAACarmichael a n ∧ shiftedPrimeGcd a n = ν) :
    S.card ≤ fixedGcdCarmichaelCount ν X a := by
  rw [fixedGcdCarmichaelCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  obtain ⟨hle, hacc, hgcd⟩ := hS n hn
  rw [Finset.mem_filter]
  exact ⟨(mem_icc_floor_iff_of_isAACarmichael hacc).mpr hle, hacc, hgcd⟩

/-- An integer `a` and a natural number `ν` have opposite parity if one is even and the other is
odd. -/
def OppositeParity (a : ℤ) (ν : ℕ) : Prop :=
  (Even a ∧ Odd ν) ∨ (Odd a ∧ Even ν)

/-- Unfolded definition of `OppositeParity`. -/
theorem oppositeParity_def (a : ℤ) (ν : ℕ) :
    OppositeParity a ν = ((Even a ∧ Odd ν) ∨ (Odd a ∧ Even ν)) :=
  by rfl

/-- Logical equivalence unfolding `OppositeParity`. -/
@[simp, grind =]
theorem oppositeParity_iff {a : ℤ} {ν : ℕ} :
    OppositeParity a ν ↔ (Even a ∧ Odd ν) ∨ (Odd a ∧ Even ν) :=
  by rfl

/-- `OppositeParity a ν` holds if and only if `Even a ↔ Odd ν`. -/
theorem OppositeParity.even_iff_odd {a : ℤ} {ν : ℕ} :
    OppositeParity a ν ↔ (Even a ↔ Odd ν) := by
  rw [oppositeParity_iff, ← Int.not_even_iff_odd, ← Nat.not_odd_iff_even]
  tauto

/-- `OppositeParity a ν` holds if and only if `Odd a ↔ Even ν`. -/
theorem OppositeParity.odd_iff_even {a : ℤ} {ν : ℕ} :
    OppositeParity a ν ↔ (Odd a ↔ Even ν) := by
  rw [oppositeParity_iff, ← Int.not_odd_iff_even, ← Nat.not_even_iff_odd]
  tauto

/-- `OppositeParity a ν` holds if and only if `a + (ν : ℤ)` is odd. -/
theorem OppositeParity.odd_add {a : ℤ} {ν : ℕ} :
    OppositeParity a ν ↔ Odd (a + (ν : ℤ)) := by
  rw [Int.odd_add, OppositeParity.odd_iff_even, Int.even_natCast]

/-- The iterated logarithm exponent ratio `log (log (log (log X))) / log (log (log X))`. -/
noncomputable def iterLogRatio (X : ℝ) : ℝ :=
  Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X))

/-- Unfolded definition of `iterLogRatio`. -/
theorem iterLogRatio_def (X : ℝ) :
    iterLogRatio X =
      Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)) :=
  by rfl

/-- `iterLogRatio X` is strictly positive for all `X > exp (exp (exp 1))`. -/
theorem iterLogRatio_pos {X : ℝ} (hX : Real.exp (Real.exp (Real.exp 1)) < X) :
    0 < iterLogRatio X := by
  have h1 : Real.exp (Real.exp 1) < Real.log X := by
    rw [← Real.log_exp (Real.exp (Real.exp 1))]
    exact Real.log_lt_log (Real.exp_pos _) hX
  have h2 : Real.exp 1 < Real.log (Real.log X) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) h1
  have h3 : 1 < Real.log (Real.log (Real.log X)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) h2
  rw [iterLogRatio_def]
  exact div_pos (Real.log_pos h3) (by linarith)

/-! ### Unconditional Proof of the Degenerate `a = 0` Case -/

/-- If `0` and `(ν : ℤ)` are coprime in `ℤ`, then `ν = 1`. -/
theorem eq_one_of_isCoprime_zero_left {ν : ℕ} (hcop : IsCoprime (0 : ℤ) (ν : ℤ)) : ν = 1 := by
  have hu : IsUnit (ν : ℤ) := isCoprime_zero_left.mp hcop
  simpa using Int.isUnit_iff_natAbs_eq.mp hu

/-- For every odd prime `p ≥ 3`, `2 * p` is a `(0, 0)`-Carmichael number. -/
theorem isAACarmichael_zero_two_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    IsAACarmichael 0 (2 * p) := by
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hdvd
    have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  have hsq : Squarefree (2 * p) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hp.squarefree⟩
  have hnp : ¬ (2 * p).Prime := by
    rw [Nat.prime_mul_iff]
    rintro (⟨_, hp1⟩ | ⟨_, h21⟩) <;> omega
  refine ⟨by omega, hnp, hsq, fun q _ hqn ↦ ?_⟩
  simpa using Int.ofNat_dvd.mpr hqn

/-- For every odd prime `p ≥ 3`, the shifted prime-factor GCD of `2 * p` at `a = 0` equals `1`. -/
theorem shiftedPrimeGcd_zero_two_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    shiftedPrimeGcd 0 (2 * p) = 1 := by
  have hne0 : 2 * p ≠ 0 := by omega
  have h2_mem : 2 ∈ (2 * p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 p, hne0⟩
  have hp_mem : p ∈ (2 * p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left p 2, hne0⟩
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hdvd
    have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  refine shiftedPrimeGcd_eq_of_dvd_of_exists_gcd_eq (fun q _ ↦ one_dvd _) h2_mem hp_mem ?_
  simpa [Int.gcd_def] using hcop

private lemma log_le_half_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have hsplit : Real.log y = Real.log 2 + Real.log (y / 2) := by
    rw [← Real.log_mul two_ne_zero (by positivity), mul_div_cancel₀ _ two_ne_zero]
  have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
  have hy2 : Real.log (y / 2) ≤ y / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hy)
  linarith

private lemma sq_div_two_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ Real.exp y := by
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  linarith

private lemma exists_theta_ge_half_self :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x / 2 ≤ Chebyshev.theta x := by
  refine ⟨100 ^ 4, by norm_num, fun x hx ↦ ?_⟩
  set t : ℝ := √(√x)
  have hx0 : 0 ≤ x := by linarith
  have hsqrt_x : √x = t ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg x)).symm
  have hx_eq : x = t ^ 4 := by
    calc x = (√x) ^ 2 := (Real.sq_sqrt hx0).symm
      _ = (t ^ 2) ^ 2 := by rw [hsqrt_x]
      _ = t ^ 4 := by ring
  have h10000 : (10000 : ℝ) ≤ √x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht100 : (100 : ℝ) ≤ t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht_pos : 0 < t := by linarith
  have hlog_x : Real.log x ≤ 4 * t := by
    have h1 : Real.log x = Real.log (√x) + Real.log (√x) := by
      rw [← Real.log_mul (by linarith) (by linarith), Real.mul_self_sqrt hx0]
    have h2 : Real.log (√x) = Real.log t + Real.log t := by
      rw [← Real.log_mul ht_pos.ne' ht_pos.ne', Real.mul_self_sqrt (Real.sqrt_nonneg x)]
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hlog_x2 : Real.log (x + 2) ≤ 1 + 4 * t := by
    have hx2 : x + 2 ≤ 2 * x := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    calc Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hx2
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 1 + 4 * t := by linarith
  have ht3_le : t ^ 3 ≤ x / 100 := by
    have hmul : 100 * t ^ 3 ≤ t * t ^ 3 :=
      mul_le_mul_of_nonneg_right ht100 (by positivity)
    rw [hx_eq]
    linarith
  have ht_le : t ≤ x / 100 := by
    have ht_le3 : t ≤ t ^ 3 := by nlinarith
    linarith
  have hlog2_lb : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul_log2 : (x - 1) * (0.69 : ℝ) ≤ (x - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2_lb.le (by linarith)
  have hsqrt_log : 2 * √x * Real.log x ≤ 8 * t ^ 3 := by
    rw [hsqrt_x]
    nlinarith [sq_nonneg t]
  linarith [Chebyshev.theta_ge' (by linarith : 1 ≤ x)]

private lemma odd_primes_le_half_lower_bound :
    ∃ X₁ : ℝ, 16 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (8 * Real.log X) ≤ (fixedGcdCarmichaelCount 1 X 0 : ℝ) := by
  obtain ⟨X₀, _, htheta⟩ := exists_theta_ge_half_self
  refine ⟨max (2 * X₀) 16, le_max_right _ _, fun X hX ↦ ?_⟩
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hX_half : X₀ ≤ X / 2 := by linarith [(le_max_left (2 * X₀) 16).trans hX]
  have htheta_ge : X / 4 ≤ Chebyshev.theta (X / 2) := by
    linarith [htheta (X / 2) hX_half]
  set P : Finset ℕ := (Finset.Icc 3 ⌊X / 2⌋₊).filter Nat.Prime
  have hfl2 : 2 ≤ ⌊X / 2⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hfilter_eq : (Finset.Icc 0 ⌊X / 2⌋₊).filter Nat.Prime = insert 2 P := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hle, hp⟩
      rcases eq_or_ne p 2 with rfl | hne
      · exact Or.inl rfl
      · have hp2 : 2 ≤ p := hp.two_le
        exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (rfl | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨hfl2, Nat.prime_two⟩
      · exact ⟨hle, hp⟩
  have h2_not_mem : 2 ∉ P := by simp [P]
  have htheta_split : Chebyshev.theta (X / 2) = Real.log 2 + ∑ p ∈ P, Real.log p := by
    rw [Chebyshev.theta_eq_sum_Icc, hfilter_eq, Finset.sum_insert h2_not_mem]
    norm_cast
  have hsum_le : ∑ p ∈ P, Real.log p ≤ (P.card : ℝ) * Real.log X := by
    calc ∑ p ∈ P, Real.log p
        ≤ ∑ _ ∈ P, Real.log X := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hp_icc, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp3, hple⟩ := Finset.mem_Icc.mp hp_icc
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hp_le_X : (p : ℝ) ≤ X := by
            have h1 : (p : ℝ) ≤ X / 2 :=
              (Nat.cast_le.mpr hple).trans (Nat.floor_le (by linarith))
            linarith
          exact Real.log_le_log hp_pos hp_le_X
      _ = (P.card : ℝ) * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : P.card ≤ fixedGcdCarmichaelCount 1 X 0 := by
    have hinj : Function.Injective (fun p : ℕ ↦ 2 * p) :=
      mul_right_injective₀ (by norm_num : 2 ≠ 0)
    rw [← Finset.card_image_of_injective P hinj]
    refine card_le_fixedGcdCarmichaelCount fun n hn ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hp_icc, hp_prime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hple⟩ := Finset.mem_Icc.mp hp_icc
    have hp_le : (p : ℝ) ≤ X / 2 := (Nat.cast_le.mpr hple).trans (Nat.floor_le (by linarith))
    refine ⟨?_, isAACarmichael_zero_two_mul_prime hp_prime hp3,
      shiftedPrimeGcd_zero_two_mul_prime hp_prime hp3⟩
    calc ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
      _ ≤ 2 * (X / 2) := by linarith
      _ = X := by ring
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hprod : X / 8 ≤ (fixedGcdCarmichaelCount 1 X 0 : ℝ) * Real.log X := by
    have hcard_r : (P.card : ℝ) ≤ (fixedGcdCarmichaelCount 1 X 0 : ℝ) := by exact_mod_cast hcard_le
    calc X / 8 ≤ X / 4 - 1 := by linarith
      _ ≤ Chebyshev.theta (X / 2) - Real.log 2 := by linarith
      _ = ∑ p ∈ P, Real.log p := by linarith [htheta_split]
      _ ≤ (P.card : ℝ) * Real.log X := hsum_le
      _ ≤ (fixedGcdCarmichaelCount 1 X 0 : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right hcard_r hlogX_pos.le
  rw [show X / (8 * Real.log X) = (X / 8) / Real.log X by ring]
  exact (div_le_iff₀ hlogX_pos).mpr hprod

/-- Unconditional lower bound in the degenerate shift case `a = 0`: for every `ε > 0` and all
sufficiently large `X`, `X ^ (1 - (2 + ε) * iterLogRatio X) ≤ C₁(X, 0)`. -/
theorem fixedGcdCarmichaelCount_zero_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (fixedGcdCarmichaelCount 1 X 0 : ℝ) := by
  obtain ⟨X₁, hX₁16, hprime_lb⟩ := odd_primes_le_half_lower_bound
  set E₄ : ℝ := Real.exp (Real.exp (Real.exp (Real.exp 1)))
  refine Filter.eventually_atTop.mpr ⟨max X₁ (max (Real.exp 8) E₄), fun X hX ↦ ?_⟩
  have hXX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hXexp8 : Real.exp 8 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXE₄ : E₄ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX_pos : 0 < X := by linarith
  set L₁ : ℝ := Real.log X
  set L₂ : ℝ := Real.log L₁
  set L₃ : ℝ := Real.log L₂
  set L₄ : ℝ := Real.log L₃
  have hL₁_ge8 : 8 ≤ L₁ := by
    have h := Real.log_le_log (Real.exp_pos 8) hXexp8
    rwa [Real.log_exp] at h
  have hL₁_ge : Real.exp (Real.exp (Real.exp 1)) ≤ L₁ := by
    have h := Real.log_le_log (Real.exp_pos _) hXE₄
    rwa [Real.log_exp] at h
  have hL₂_ge : Real.exp (Real.exp 1) ≤ L₂ := by
    have h := Real.log_le_log (Real.exp_pos _) hL₁_ge
    rwa [Real.log_exp] at h
  have hL₃_ge : Real.exp 1 ≤ L₃ := by
    have h := Real.log_le_log (Real.exp_pos _) hL₂_ge
    rwa [Real.log_exp] at h
  have hL₄_ge1 : 1 ≤ L₄ := by
    have h := Real.log_le_log (Real.exp_pos 1) hL₃_ge
    rwa [Real.log_exp] at h
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.exp_pos _) hL₂_ge
  have hL₃_pos : 0 < L₃ := lt_of_lt_of_le (Real.exp_pos 1) hL₃_ge
  have hlog8_le : Real.log 8 ≤ L₂ := Real.log_le_log (by norm_num) hL₁_ge8
  have hL₂L₃_le : L₂ * L₃ ≤ L₁ := by
    have h1 : L₃ ≤ L₂ / 2 := log_le_half_self hL₂_pos
    have h2 : L₂ ^ 2 / 2 ≤ Real.exp L₂ := sq_div_two_le_exp hL₂_pos.le
    have hexpL₂ : Real.exp L₂ = L₁ := Real.exp_log (by linarith)
    calc L₂ * L₃ ≤ L₂ * (L₂ / 2) := mul_le_mul_of_nonneg_left h1 hL₂_pos.le
      _ = L₂ ^ 2 / 2 := by ring
      _ ≤ L₁ := hexpL₂ ▸ h2
  have hL₂_div : L₂ ≤ L₁ / L₃ := (le_div_iff₀ hL₃_pos).mpr hL₂L₃_le
  have h2ε : 2 ≤ (2 + ε) * L₄ := by nlinarith
  have hexp_ineq : Real.log (8 * L₁) ≤ (2 + ε) * iterLogRatio X * L₁ := by
    have hsplit : Real.log (8 * L₁) = Real.log 8 + L₂ :=
      Real.log_mul (by norm_num) (by linarith)
    have hratio : iterLogRatio X = L₄ / L₃ := rfl
    calc Real.log (8 * L₁) = Real.log 8 + L₂ := hsplit
      _ ≤ 2 * L₂ := by linarith
      _ ≤ 2 * (L₁ / L₃) := by linarith
      _ ≤ ((2 + ε) * L₄) * (L₁ / L₃) :=
          mul_le_mul_of_nonneg_right h2ε (div_nonneg (by linarith) hL₃_pos.le)
      _ = (2 + ε) * iterLogRatio X * L₁ := by rw [hratio]; ring
  have hrpow_le : X ^ (1 - (2 + ε) * iterLogRatio X) ≤ X / (8 * L₁) := by
    rw [Real.rpow_def_of_pos hX_pos]
    have hrew : L₁ * (1 - (2 + ε) * iterLogRatio X) =
        L₁ - (2 + ε) * iterLogRatio X * L₁ := by ring
    rw [hrew, sub_eq_add_neg, Real.exp_add, Real.exp_log hX_pos]
    have h8L₁_pos : 0 < 8 * L₁ := by linarith
    have hexp_le : Real.exp (-((2 + ε) * iterLogRatio X * L₁)) ≤ (8 * L₁)⁻¹ := by
      rw [← Real.exp_log h8L₁_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc X * Real.exp (-((2 + ε) * iterLogRatio X * L₁))
        ≤ X * (8 * L₁)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hX_pos.le
      _ = X / (8 * L₁) := (div_eq_mul_inv X (8 * L₁)).symm
  exact hrpow_le.trans (hprime_lb X hXX₁)

/-- Unconditional lower bound for any `ν` coprime to `a = 0`: since `IsCoprime (0 : ℤ) (ν : ℤ)`
forces `ν = 1`, `C_ν(X, 0) ≥ X ^ (1 - (2 + ε) * iterLogRatio X)` eventually holds. -/
theorem fixedGcdCarmichaelCount_zero_shift_lower_bound {ν : ℕ}
    (hcop : IsCoprime (0 : ℤ) (ν : ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (fixedGcdCarmichaelCount ν X 0 : ℝ) := by
  rw [eq_one_of_isCoprime_zero_left hcop]
  exact fixedGcdCarmichaelCount_zero_lower_bound hε

/-! ### Concrete Non-Degenerate Intended-Domain Benchmarks -/

private lemma three_prime_isAACarmichael_and_gcd {a : ℤ} {p₁ p₂ p₃ n ν : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (hn : p₁ * p₂ * p₃ = n)
    (hd₁ : (p₁ : ℤ) - a ∣ (n : ℤ) - a) (hd₂ : (p₂ : ℤ) - a ∣ (n : ℤ) - a)
    (hd₃ : (p₃ : ℤ) - a ∣ (n : ℤ) - a)
    (hgcd : Nat.gcd (((p₁ : ℤ) - a).natAbs)
      (Nat.gcd (((p₂ : ℤ) - a).natAbs) (((p₃ : ℤ) - a).natAbs)) = ν) :
    IsAACarmichael a n ∧ shiftedPrimeGcd a n = ν := by
  subst hn
  have hne12 : p₁ ≠ p₂ := ne_of_lt h12
  have hne13 : p₁ ≠ p₃ := ne_of_lt (h12.trans h23)
  have hne23 : p₂ ≠ p₃ := ne_of_lt h23
  have hcop12 : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne12
  have hcop13 : p₁.Coprime p₃ := (Nat.coprime_primes hp₁ hp₃).mpr hne13
  have hcop23 : p₂.Coprime p₃ := (Nat.coprime_primes hp₂ hp₃).mpr hne23
  have hcop12_3 : (p₁ * p₂).Coprime p₃ := hcop13.mul_left hcop23
  have hsq12 : Squarefree (p₁ * p₂) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop12, hp₁.squarefree, hp₂.squarefree⟩
  have hsq : Squarefree (p₁ * p₂ * p₃) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop12_3, hsq12, hp₃.squarefree⟩
  have hpf : (p₁ * p₂ * p₃).primeFactors = {p₁, p₂, p₃} := by
    rw [Nat.primeFactors_mul (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero,
      Nat.primeFactors_mul hp₁.ne_zero hp₂.ne_zero,
      hp₁.primeFactors, hp₂.primeFactors, hp₃.primeFactors]
    ext q
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hcard : 2 ≤ (p₁ * p₂ * p₃).primeFactors.card := by
    rw [hpf, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    norm_num
  have hacc : IsAACarmichael a (p₁ * p₂ * p₃) := by
    refine isAACarmichael_of_squarefree_two_le_card hsq hcard fun q hq ↦ ?_
    rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hd₁
    · exact hd₂
    · exact hd₃
  have hgcd_eq : shiftedPrimeGcd a (p₁ * p₂ * p₃) = ν := by
    rw [shiftedPrimeGcd_def, hpf, Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_singleton,
      normalize_eq, gcd_eq_nat_gcd, gcd_eq_nat_gcd]
    exact hgcd
  exact ⟨hacc, hgcd_eq⟩

/-- `561 = 3 * 11 * 17` is a `(1, 1)`-Carmichael number with shifted prime-factor GCD `2`
(positive odd `a = 1`, even `ν = 2`). -/
theorem isAACarmichael_one_561 : IsAACarmichael 1 561 ∧ shiftedPrimeGcd 1 561 = 2 := by
  refine three_prime_isAACarmichael_and_gcd (p₁ := 3) (p₂ := 11) (p₃ := 17)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- `399 = 3 * 7 * 19` is a `(-1, -1)`-Carmichael number with shifted prime-factor GCD `4`
(negative odd `a = -1`, even `ν = 4`). -/
theorem isAACarmichael_neg_one_399 : IsAACarmichael (-1) 399 ∧ shiftedPrimeGcd (-1) 399 = 4 := by
  refine three_prime_isAACarmichael_and_gcd (p₁ := 3) (p₂ := 7) (p₃ := 19)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- `165 = 3 * 5 * 11` is a `(-3, -3)`-Carmichael number with shifted prime-factor GCD `2`
(negative odd `a = -3` with `|a| > 1`, even `ν = 2`). -/
theorem isAACarmichael_neg_three_165 : IsAACarmichael (-3) 165 ∧ shiftedPrimeGcd (-3) 165 = 2 := by
  refine three_prime_isAACarmichael_and_gcd (p₁ := 3) (p₂ := 5) (p₃ := 11)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- `1595 = 5 * 11 * 29` is a `(2, 2)`-Carmichael number with shifted prime-factor GCD `3`
(nonzero even `a = 2`, odd `ν = 3`). -/
theorem isAACarmichael_two_1595 : IsAACarmichael 2 1595 ∧ shiftedPrimeGcd 2 1595 = 3 := by
  refine three_prime_isAACarmichael_and_gcd (p₁ := 5) (p₂ := 11) (p₃ := 29)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-! ### `(a, b)`-Carmichael Nomenclature and Classical Counting Function `C(X)` -/

/-- Zheng's `(a, b)`-Carmichael predicate: a composite squarefree natural number `n > 1` such that
`(p : ℤ) - a ∣ (n : ℤ) - b` for every prime divisor `p` of `n`. -/
def IsABCarmichael (a b : ℤ) (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) - a ∣ (n : ℤ) - b

/-- Unfolded definition of `IsABCarmichael`. -/
theorem isABCarmichael_def (a b : ℤ) (n : ℕ) :
    IsABCarmichael a b n =
      (1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) - a ∣ (n : ℤ) - b) :=
  by rfl

/-- Logical equivalence unfolding `IsABCarmichael`. -/
@[simp, grind =]
theorem isABCarmichael_iff {a b : ℤ} {n : ℕ} :
    IsABCarmichael a b n ↔
      1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) - a ∣ (n : ℤ) - b :=
  by rfl

/-- Diagonal `(a, a)` specialization of `IsABCarmichael` coincides with `IsAACarmichael`. -/
@[grind =]
theorem isABCarmichael_self_iff {a : ℤ} {n : ℕ} :
    IsABCarmichael a a n ↔ IsAACarmichael a n := by rfl

/-- File-local computable decidability instance for `Nat.IsCarmichael`. -/
local instance instDecidablePredIsCarmichael : DecidablePred Nat.IsCarmichael :=
  fun _ ↦ decidable_of_iff _ isAACarmichael_one_iff_isCarmichael

/-- The classical Carmichael counting function `C(X)` counting Carmichael numbers `n ≤ X`. -/
noncomputable def classicalCarmichaelCount (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter Nat.IsCarmichael).card

/-- Unfolded definition of `classicalCarmichaelCount`. -/
theorem classicalCarmichaelCount_def (X : ℝ) :
    classicalCarmichaelCount X = ((Finset.Icc 1 ⌊X⌋₊).filter Nat.IsCarmichael).card :=
  by rfl

/-- `C(X)` coincides with `C(X, 1)` (`carmichaelCount X 1`). -/
@[simp, grind =]
theorem classicalCarmichaelCount_eq_carmichaelCount_one (X : ℝ) :
    classicalCarmichaelCount X = carmichaelCount X 1 := by
  rw [classicalCarmichaelCount_def, carmichaelCount_def]
  congr 1

/-! ### Finite-Threshold Heath-Brown Bound (`Conjecture 2`) -/

/-- Finite-threshold integer-residue Heath-Brown least-prime bound at exponent `A` and threshold
`l₀`: for every modulus `l ≥ l₀` and every integer residue `b : ℤ` coprime to `l`, there exists a
prime `p ≡ b [ZMOD (l : ℤ)]` with `(p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A`. -/
def HeathBrownWeakBoundAt (A : ℝ) (l₀ : ℕ) : Prop :=
  ∀ l : ℕ, l₀ ≤ l → ∀ b : ℤ, IsCoprime b (l : ℤ) →
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
      (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A

/-- Unfolded definition of `HeathBrownWeakBoundAt`. -/
theorem heathBrownWeakBoundAt_def (A : ℝ) (l₀ : ℕ) :
    HeathBrownWeakBoundAt A l₀ =
      (∀ l : ℕ, l₀ ≤ l → ∀ b : ℤ, IsCoprime b (l : ℤ) →
        ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
          (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A) :=
  by rfl

/-- Logical equivalence unfolding `HeathBrownWeakBoundAt`. -/
@[simp, grind =]
theorem heathBrownWeakBoundAt_iff {A : ℝ} {l₀ : ℕ} :
    HeathBrownWeakBoundAt A l₀ ↔
      ∀ l : ℕ, l₀ ≤ l → ∀ b : ℤ, IsCoprime b (l : ℤ) →
        ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
          (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A :=
  by rfl

/-- For any positive modulus `l ≥ 1`, quantifying over integer residues `IsCoprime b (l : ℤ)`
matches quantifying over natural residues `Nat.Coprime b l`. -/
theorem heathBrownWeakBoundAt_iff_nat {A : ℝ} {l : ℕ} (hl : 1 ≤ l) :
    (∀ b : ℤ, IsCoprime b (l : ℤ) →
        ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
          (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A) ↔
      (∀ b : ℕ, Nat.Coprime b l →
        ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
          (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A) := by
  constructor
  · intro h b hb
    obtain ⟨p, hp, hmod, hlt⟩ := h (b : ℤ) (Nat.isCoprime_iff_coprime.mpr hb)
    exact ⟨p, hp, Int.natCast_modEq_iff.mp hmod, hlt⟩
  · intro h b hb
    have hl_pos : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl
    set b₀ : ℕ := (b % (l : ℤ)).toNat
    have hb₀_eq : (b₀ : ℤ) = b % (l : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b hl_pos.ne')
    have hb₀_mod : (b₀ : ℤ) ≡ b [ZMOD (l : ℤ)] := by
      rw [hb₀_eq]
      exact Int.mod_modEq b (l : ℤ)
    have hb₀_copZ : IsCoprime (b₀ : ℤ) (l : ℤ) := by
      obtain ⟨u, v, huv⟩ := hb
      obtain ⟨q, hq⟩ := hb₀_mod.symm.dvd
      refine ⟨u, v - u * q, ?_⟩
      calc u * (b₀ : ℤ) + (v - u * q) * (l : ℤ)
          = u * ((b₀ : ℤ) - b - (l : ℤ) * q) + (u * b + v * (l : ℤ)) := by ring
        _ = 1 := by rw [hq, sub_self, mul_zero, zero_add, huv]
    obtain ⟨p, hp, hmod, hlt⟩ := h b₀ (Nat.isCoprime_iff_coprime.mp hb₀_copZ)
    exact ⟨p, hp, (Int.natCast_modEq_iff.mpr hmod).trans hb₀_mod, hlt⟩

/-- Equivalence between `Nat.HeathBrownLeastPrimeAPConjecture` and the existence of `A ≥ 2` and
`l₀ ≥ 3` satisfying `HeathBrownWeakBoundAt A l₀`. -/
theorem heathBrownLeastPrimeAPConjecture_iff_exists_weakBoundAt :
    Nat.HeathBrownLeastPrimeAPConjecture ↔
      ∃ A : ℝ, 2 ≤ A ∧ ∃ l₀ : ℕ, 3 ≤ l₀ ∧ HeathBrownWeakBoundAt A l₀ := by
  rw [Nat.heathBrownLeastPrimeAPConjecture_iff]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ exists_congr fun l₀ ↦
    and_congr_right fun hl₀ ↦ ?_
  exact forall₂_congr fun l hl ↦ (heathBrownWeakBoundAt_iff_nat (by omega)).symm

/-- Extract explicit exponent `A ≥ 2`, threshold `l₀ ≥ 3`, and `HeathBrownWeakBoundAt A l₀` from
`Nat.HeathBrownLeastPrimeAPConjecture`. -/
theorem exists_heathBrownWeakBoundAt_of_leastPrimeAP
    (hHB : Nat.HeathBrownLeastPrimeAPConjecture) :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ l₀ : ℕ, 3 ≤ l₀ ∧ HeathBrownWeakBoundAt A l₀ :=
  heathBrownLeastPrimeAPConjecture_iff_exists_weakBoundAt.mp hHB

end Papers.arxiv_2607_02738


