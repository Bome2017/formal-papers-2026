module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himaghna Roy Choudhury, Shicheng Wei,
   "Prime Quadruplets and Jump Conditions on Arithmetic Functions", arXiv:2606.10331,
   https://arxiv.org/abs/2606.10331. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10331.Defs

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Squarefree Semiprime Characterization and Residue Congruences (`arXiv:2606.10331`)

Formalization of Sections 1–2 of Himaghna Roy Choudhury and Shicheng Wei,
*Prime Quadruplets and Jump Conditions on Arithmetic Functions* (`arXiv:2606.10331`):
* the complete iff characterization when `n = p * q` (`p < q` primes) and `n + 12 = p' * q'`
  (`p' < q'` primes) satisfy both jump conditions;
* the intrinsic formulation in terms of `Nat.IsSemiprime` and `Squarefree`;
* the unconditional `n ≡ 65 [MOD 72]` residue theorem for prime quadruplets `p * (p + 8)` via the
  Chinese Remainder Theorem (`8` and `9`);
* the conditional consequence `McCranieConjecture → StephanResidueConjecture`; and
* the conditional bridge from `McCranieConjecture` and infinitely many composite jump solutions to
  `PrimeQuadrupletsInfinite` (together with the unconditional converse that every prime quadruplet
  produces a composite jump solution).

## Main declarations

- `Papers.arxiv_2606_10331.totient_mul_distinct_primes`,
  `Papers.arxiv_2606_10331.sigma_one_mul_distinct_primes`: explicit formulas
  `φ (r * s) = (r - 1) * (s - 1)` and `σ 1 (r * s) = (r + 1) * (s + 1)` for distinct primes.
- `Papers.arxiv_2606_10331.isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet`: every
  prime quadruplet `p` produces a composite jump solution `p * (p + 8)`.
- `satisfiesJumpConditions_semiprime_iff`: Theorem 2.2 in exact factorized form (`p < q`, `p' <
  q'`).
- `Papers.arxiv_2606_10331.satisfiesJumpConditions_semiprime_iff_unordered`: unordered variant of
  Theorem 2.2 matching `{p', q'} = {p + 2, p + 6}`.
- `Papers.arxiv_2606_10331.satisfiesJumpConditions_of_isSemiprime_squarefree_iff`: intrinsic
  squarefree-semiprime characterization via `Nat.IsSemiprime` and `Squarefree`.
- `Papers.arxiv_2606_10331.mul_add_eight_modEq_65_of_isPrimeQuadruplet`: Corollary 2.4
  (`\label{cor:residue}`, unconditional part): `p * (p + 8) ≡ 65 [MOD 72]` for every prime
  quadruplet `p` (with `p ≥ 5` automatic from `IsPrimeQuadruplet.five_le`).
- `Papers.arxiv_2606_10331.stephanResidueConjecture_of_mcCranieConjecture`: Corollary 2.4
  (`\label{cor:residue}`, conditional part): `McCranieConjecture → StephanResidueConjecture`.
- `Papers.arxiv_2606_10331.primeQuadrupletsInfinite_of_mcCranieConjecture`: Section 1 bridge
  showing `McCranieConjecture` and infinitely many composite jump solutions imply
  `PrimeQuadrupletsInfinite`.
- `Papers.arxiv_2606_10331.semiprime_witness_65`,
  `Papers.arxiv_2606_10331.semiprime_witness_209`,
  `Papers.arxiv_2606_10331.semiprime_negative_witness_14`: concrete intended-domain joint
  satisfiability and case-split witnesses for the squarefree semiprime characterization.

## Source correspondence

- `main.tex` (`arXiv:2606.10331`):
  - Section 1:
    - `Papers.arxiv_2606_10331.isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet`,
    - `Papers.arxiv_2606_10331.primeQuadrupletsInfinite_of_mcCranieConjecture`.
  - Section 2:
    - `\label{thm:semiprime-char}`:
      `Papers.arxiv_2606_10331.satisfiesJumpConditions_semiprime_iff`,
      `Papers.arxiv_2606_10331.satisfiesJumpConditions_semiprime_iff_unordered`,
      `Papers.arxiv_2606_10331.satisfiesJumpConditions_of_isSemiprime_squarefree_iff`,
      `Papers.arxiv_2606_10331.semiprime_witness_65`,
      `Papers.arxiv_2606_10331.semiprime_witness_209`,
      `Papers.arxiv_2606_10331.semiprime_negative_witness_14`.
    - `\label{cor:residue}`:
      `Papers.arxiv_2606_10331.mul_add_eight_modEq_65_of_isPrimeQuadruplet`,
      `Papers.arxiv_2606_10331.stephanResidueConjecture_of_mcCranieConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_10331

open ArithmeticFunction Nat
open scoped ArithmeticFunction.sigma

/-! ### 1. Distinct-Prime Formulas and Prime-Quadruplet Solutions -/

/-- For distinct primes `r ≠ s`, `φ (r * s) = (r - 1) * (s - 1)`. -/
theorem totient_mul_distinct_primes {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
    φ (r * s) = (r - 1) * (s - 1) := by
  have hcop : r.Coprime s := (Nat.coprime_primes hr hs).mpr hne
  rw [Nat.totient_mul hcop, Nat.totient_prime hr, Nat.totient_prime hs]

/-- For distinct primes `r ≠ s`, `σ 1 (r * s) = (r + 1) * (s + 1)`. -/
theorem sigma_one_mul_distinct_primes {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
    σ 1 (r * s) = (r + 1) * (s + 1) := by
  have hcop : r.Coprime s := (Nat.coprime_primes hr hs).mpr hne
  have hsig (t : ℕ) (ht : t.Prime) : σ 1 t = t + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, ht.divisors,
      Finset.sum_pair ht.ne_one.symm, add_comm]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    hsig r hr, hsig s hs]

/-- Every prime quadruplet `(p, p + 2, p + 6, p + 8)` yields a composite jump solution
`n = p * (p + 8)`. -/
theorem isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet {p : ℕ}
    (hp : IsPrimeQuadruplet p) :
    IsCompositeJumpSolution (p * (p + 8)) := by
  refine ⟨hp.isComposite_mul, ?_⟩
  rcases hp with ⟨hp0, hp2, hp6, hp8⟩
  have h1 : p ≠ p + 8 := by omega
  have h2 : p + 2 ≠ p + 6 := by omega
  have hadd : p * (p + 8) + 12 = (p + 2) * (p + 6) := by ring
  rw [satisfiesJumpConditions_iff, hadd, totient_mul_distinct_primes hp0 hp8 h1,
    totient_mul_distinct_primes hp2 hp6 h2, sigma_one_mul_distinct_primes hp0 hp8 h1,
    sigma_one_mul_distinct_primes hp2 hp6 h2]
  have hp1 : 1 ≤ p := hp0.one_le
  have hp3 : 1 ≤ p + 2 := by omega
  have hp7 : 1 ≤ p + 6 := by omega
  have hp9 : 1 ≤ p + 8 := by omega
  constructor
  · zify [hp1, hp3, hp7, hp9]; ring
  · ring

/-! ### 2. Semiprime Characterization -/

/-- Exact integer classification of `u^2 - v^2 = 48` for integers `0 ≤ v < u`:
`(u, v) ∈ {(13, 11), (8, 4), (7, 1)}`. -/
private lemma sq_sub_sq_eq_48_cases {u v : ℤ} (hv : 0 ≤ v) (huv : v < u)
    (heq : u ^ 2 - v ^ 2 = 48) :
    (u = 13 ∧ v = 11) ∨ (u = 8 ∧ v = 4) ∨ (u = 7 ∧ v = 1) := by
  have hprod : (u - v) * (u + v) = 48 := by linarith
  have hpos1 : 0 < u - v := by omega
  have hpos2 : 0 < u + v := by omega
  have huv_le : u - v ≤ u + v := by omega
  have hsq_le : (u - v) * (u - v) ≤ 48 := by nlinarith
  have h1 : u - v ≤ 6 := by nlinarith
  have hcases : u - v = 1 ∨ u - v = 2 ∨ u - v = 3 ∨ u - v = 4 ∨ u - v = 5 ∨ u - v = 6 := by
    omega
  rcases hcases with h | h | h | h | h | h
  · have hy : u + v = 48 := by rw [h] at hprod; linarith
    omega
  · have hy : u + v = 24 := by rw [h] at hprod; linarith
    exact Or.inl ⟨by omega, by omega⟩
  · have hy : u + v = 16 := by rw [h] at hprod; linarith
    omega
  · have hy : u + v = 12 := by rw [h] at hprod; linarith
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · have hy : 5 * (u + v) = 48 := by rw [h] at hprod; linarith
    omega
  · have hy : u + v = 8 := by rw [h] at hprod; linarith
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Complete characterization of the simultaneous jump conditions when `n = p * q` (`p < q` prime)
and `n + 12 = p' * q'` (`p' < q'` prime). -/
theorem satisfiesJumpConditions_semiprime_iff {n p q p' q' : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : n = p * q)
    (hp' : p'.Prime) (hq' : q'.Prime) (hp'q' : p' < q') (hn12 : n + 12 = p' * q') :
    SatisfiesJumpConditions n ↔
      5 ≤ p ∧ q = p + 8 ∧ p' = p + 2 ∧ q' = p + 6 ∧ IsPrimeQuadruplet p := by
  constructor
  · intro ⟨hphi, hsig⟩
    have hphi_n : φ n = (p - 1) * (q - 1) := by
      rw [hn]; exact totient_mul_distinct_primes hp hq hpq.ne
    have hphi_n12 : φ (n + 12) = (p' - 1) * (q' - 1) := by
      rw [hn12]; exact totient_mul_distinct_primes hp' hq' hp'q'.ne
    have hsig_n : σ 1 n = (p + 1) * (q + 1) := by
      rw [hn]; exact sigma_one_mul_distinct_primes hp hq hpq.ne
    have hsig_n12 : σ 1 (n + 12) = (p' + 1) * (q' + 1) := by
      rw [hn12]; exact sigma_one_mul_distinct_primes hp' hq' hp'q'.ne
    rw [hphi_n, hphi_n12] at hphi
    rw [hsig_n, hsig_n12] at hsig
    have hsum : p + q = p' + q' := by
      have hp1 : 1 ≤ p := hp.one_le
      have hq1 : 1 ≤ q := hq.one_le
      have hp'1 : 1 ≤ p' := hp'.one_le
      have hq'1 : 1 ≤ q' := hq'.one_le
      have hphi_z : ((p : ℤ) - 1) * ((q : ℤ) - 1) + 12 = ((p' : ℤ) - 1) * ((q' : ℤ) - 1) := by
        zify [hp1, hq1, hp'1, hq'1] at hphi
        linarith
      have hsig_z : ((p : ℤ) + 1) * ((q : ℤ) + 1) + 12 = ((p' : ℤ) + 1) * ((q' : ℤ) + 1) := by
        zify at hsig
        linarith
      have h1 : ((p : ℤ) + 1) * ((q : ℤ) + 1) - ((p : ℤ) - 1) * ((q : ℤ) - 1) =
          2 * ((p : ℤ) + q) := by ring
      have h2 : ((p' : ℤ) + 1) * ((q' : ℤ) + 1) - ((p' : ℤ) - 1) * ((q' : ℤ) - 1) =
          2 * ((p' : ℤ) + q') := by ring
      have : (p : ℤ) + q = p' + q' := by omega
      exact_mod_cast this
    rcases hp.eq_two_or_odd with rfl | hp_odd
    · have heven : Even (p' * q') := by
        rw [← hn12, hn]
        exact ⟨q + 6, by ring⟩
      have hdiv2 : 2 ∣ p' * q' := even_iff_two_dvd.mp heven
      have hp'_eq_two : p' = 2 := by
        rcases Nat.prime_two.dvd_mul.mp hdiv2 with h2p' | h2q'
        · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp h2p').symm
        · have hq'_eq : 2 = q' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq').mp h2q'
          have := hp'.two_le
          omega
      subst hp'_eq_two
      omega
    · have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hqo
        · exfalso; have := hp.two_le; omega
        · exact hqo
      set u : ℤ := (q : ℤ) - (p : ℤ)
      set v : ℤ := (q' : ℤ) - (p' : ℤ)
      have hv0 : 0 ≤ v := by omega
      have huv : v < u := by
        have hS : (p : ℤ) + q = p' + q' := by exact_mod_cast hsum
        have hmul_lt : (p : ℤ) * q < (p' : ℤ) * q' := by
          have : (n : ℤ) = (p : ℤ) * q := by exact_mod_cast hn
          have : (n : ℤ) + 12 = (p' : ℤ) * q' := by exact_mod_cast hn12
          omega
        have hsq_lt : v ^ 2 < u ^ 2 := by
          have h1 : u ^ 2 = ((p : ℤ) + q) ^ 2 - 4 * ((p : ℤ) * q) := by
            dsimp only [u]; ring
          have h2 : v ^ 2 = ((p' : ℤ) + q') ^ 2 - 4 * ((p' : ℤ) * q') := by
            dsimp only [v]; ring
          rw [h1, h2, hS]
          omega
        nlinarith
      have hsq : u ^ 2 - v ^ 2 = 48 := by
        have hS : (p : ℤ) + q = p' + q' := by exact_mod_cast hsum
        have hmul_eq : (p : ℤ) * q + 12 = (p' : ℤ) * q' := by
          have : (n : ℤ) = (p : ℤ) * q := by exact_mod_cast hn
          have : (n : ℤ) + 12 = (p' : ℤ) * q' := by exact_mod_cast hn12
          omega
        have h1 : u ^ 2 = ((p : ℤ) + q) ^ 2 - 4 * ((p : ℤ) * q) := by
          dsimp only [u]; ring
        have h2 : v ^ 2 = ((p' : ℤ) + q') ^ 2 - 4 * ((p' : ℤ) * q') := by
          dsimp only [v]; ring
        rw [h1, h2, hS, ← hmul_eq]
        ring
      have hcases := sq_sub_sq_eq_48_cases hv0 huv hsq
      have hu_even : u % 2 = 0 := by
        dsimp only [u]
        omega
      have huv_eq : u = 8 ∧ v = 4 := by
        rcases hcases with ⟨h13, _⟩ | h84 | ⟨h7, _⟩
        · omega
        · exact h84
        · omega
      have hq_eq : q = p + 8 := by dsimp only [u] at huv_eq; omega
      have hp'_eq : p' = p + 2 := by dsimp only [u, v] at huv_eq; omega
      have hq'_eq : q' = p + 6 := by dsimp only [u, v] at huv_eq; omega
      have hquad : IsPrimeQuadruplet p := by
        refine ⟨hp, hp'_eq ▸ hp', hq'_eq ▸ hq', hq_eq ▸ hq⟩
      exact ⟨hquad.five_le, hq_eq, hp'_eq, hq'_eq, hquad⟩
  · rintro ⟨_, rfl, rfl, rfl, hquad⟩
    rw [hn]
    exact (isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet hquad).satisfiesJumpConditions

/-- Unordered-pair form of the semiprime characterization matching `{p', q'} = {p + 2, p + 6}`. -/
theorem satisfiesJumpConditions_semiprime_iff_unordered {n p q p' q' : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : n = p * q)
    (hp' : p'.Prime) (hq' : q'.Prime) (hp'q' : p' < q') (hn12 : n + 12 = p' * q') :
    SatisfiesJumpConditions n ↔
      5 ≤ p ∧ q = p + 8 ∧ ({p', q'} : Finset ℕ) = {p + 2, p + 6} ∧ IsPrimeQuadruplet p := by
  rw [satisfiesJumpConditions_semiprime_iff hp hq hpq hn hp' hq' hp'q' hn12]
  constructor
  · rintro ⟨h5, hq_eq, hp'_eq, hq'_eq, hquad⟩
    exact ⟨h5, hq_eq, by rw [hp'_eq, hq'_eq], hquad⟩
  · rintro ⟨h5, hq_eq, hset, hquad⟩
    have hp'_mem : p' ∈ ({p + 2, p + 6} : Finset ℕ) := hset ▸ Finset.mem_insert_self p' {q'}
    have hq'_mem : q' ∈ ({p + 2, p + 6} : Finset ℕ) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q')
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'_mem hq'_mem
    refine ⟨h5, hq_eq, ?_, ?_, hquad⟩ <;> omega

/-- Existence of an ordered prime factorization `m = r * s` (`r < s`) for any squarefree
semiprime `m`. -/
private lemma exists_ordered_primes_of_isSemiprime_squarefree {m : ℕ}
    (hsemi : m.IsSemiprime) (hsq : Squarefree m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ m = r * s := by
  rcases hsemi with ⟨hm0, hΩ⟩
  rw [ArithmeticFunction.cardFactors_apply] at hΩ
  obtain ⟨r, s, hlist⟩ := List.length_eq_two.mp hΩ
  have hprod : r * s = m := by
    have hp := Nat.prod_primeFactorsList hm0
    rw [hlist, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hp
    exact hp
  have hr : r.Prime :=
    Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_self)
  have hs : s.Prime :=
    Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_of_mem r List.mem_cons_self)
  have hne : r ≠ s := fun heq ↦ by
    subst heq
    exact hr.not_isUnit (hsq r ⟨1, by omega⟩)
  rcases hne.lt_or_gt with hlt | hgt
  · exact ⟨r, s, hr, hs, hlt, hprod.symm⟩
  · exact ⟨s, r, hs, hr, hgt, by rw [← hprod, mul_comm]⟩

/-- Intrinsic characterization using `Nat.IsSemiprime` and `Squarefree`: if both `n` and `n + 12`
are squarefree semiprimes, then `n` satisfies the simultaneous jump conditions if and only if
`n = p * (p + 8)` for some prime quadruplet `p` (with `p ≥ 5`). -/
theorem satisfiesJumpConditions_of_isSemiprime_squarefree_iff {n : ℕ}
    (hn_semi : n.IsSemiprime) (hn_sq : Squarefree n)
    (hn12_semi : (n + 12).IsSemiprime) (hn12_sq : Squarefree (n + 12)) :
    SatisfiesJumpConditions n ↔
      ∃ p : ℕ, 5 ≤ p ∧ IsPrimeQuadruplet p ∧ n = p * (p + 8) := by
  obtain ⟨p, q, hp, hq, hpq, hn⟩ :=
    exists_ordered_primes_of_isSemiprime_squarefree hn_semi hn_sq
  obtain ⟨p', q', hp', hq', hp'q', hn12⟩ :=
    exists_ordered_primes_of_isSemiprime_squarefree hn12_semi hn12_sq
  rw [satisfiesJumpConditions_semiprime_iff hp hq hpq hn hp' hq' hp'q' hn12]
  constructor
  · rintro ⟨h5, hq_eq, _, _, hquad⟩
    exact ⟨p, h5, hquad, by rw [hn, hq_eq]⟩
  · rintro ⟨p₀, -, hquad₀, hn_eq⟩
    have heq_mul : p * q = p₀ * (p₀ + 8) := by rw [← hn, hn_eq]
    have hp₀ : p₀.Prime := hquad₀.1
    have hp₀8 : (p₀ + 8).Prime := hquad₀.2.2.2
    have hdvd : p ∣ p₀ * (p₀ + 8) := ⟨q, heq_mul.symm⟩
    rcases hp.dvd_mul.mp hdvd with hd1 | hd2
    · have hp_eq : p = p₀ := (Nat.prime_dvd_prime_iff_eq hp hp₀).mp hd1
      subst hp_eq
      have hq_eq : q = p + 8 := Nat.mul_left_cancel hp.pos heq_mul
      have h_mul12 : p' * q' = (p + 2) * (p + 6) := by
        rw [← hn12, hn, hq_eq]; ring
      have hp'd : p' ∣ (p + 2) * (p + 6) := ⟨q', h_mul12.symm⟩
      have hp2 : (p + 2).Prime := hquad₀.2.1
      have hp6 : (p + 6).Prime := hquad₀.2.2.1
      rcases hp'.dvd_mul.mp hp'd with h1 | h2
      · have hp'_eq : p' = p + 2 := (Nat.prime_dvd_prime_iff_eq hp' hp2).mp h1
        have hq'_eq : q' = p + 6 :=
          Nat.mul_left_cancel hp2.pos (by rw [← h_mul12, hp'_eq])
        exact ⟨hquad₀.five_le, hq_eq, hp'_eq, hq'_eq, hquad₀⟩
      · have hp'_eq : p' = p + 6 := (Nat.prime_dvd_prime_iff_eq hp' hp6).mp h2
        have hq'_eq : q' = p + 2 := by
          have : (p + 6) * q' = (p + 6) * (p + 2) := by
            calc (p + 6) * q' = p' * q' := by rw [hp'_eq]
              _ = (p + 2) * (p + 6) := h_mul12
              _ = (p + 6) * (p + 2) := by ring
          exact Nat.mul_left_cancel hp6.pos this
        omega
    · have hp_eq : p = p₀ + 8 := (Nat.prime_dvd_prime_iff_eq hp hp₀8).mp hd2
      have hq_eq : q = p₀ := by
        have : (p₀ + 8) * q = (p₀ + 8) * p₀ := by
          calc (p₀ + 8) * q = p * q := by rw [hp_eq]
            _ = p₀ * (p₀ + 8) := heq_mul
            _ = (p₀ + 8) * p₀ := by ring
        exact Nat.mul_left_cancel hp₀8.pos this
      omega

/-! ### 3. Residue Modulo 72 and Conditional Bridge -/

/-- Unconditional residue theorem: for every prime quadruplet `(p, p + 2, p + 6, p + 8)`,
`p * (p + 8) ≡ 65 [MOD 72]`. -/
theorem mul_add_eight_modEq_65_of_isPrimeQuadruplet {p : ℕ} (hp : IsPrimeQuadruplet p) :
    p * (p + 8) ≡ 65 [MOD 72] := by
  have hp5 : 5 ≤ p := hp.five_le
  have hp_prime : p.Prime := hp.1
  have hp2_prime : (p + 2).Prime := hp.2.1
  have hmod8 : p * (p + 8) ≡ 1 [MOD 8] := by
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
    set k := p / 2
    have hk : p = 2 * k + 1 := by omega
    rw [Nat.ModEq, hk]
    have hev : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (2 * m + 1), by rw [hm]; ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by rw [hm]; ring⟩
    obtain ⟨t, ht⟩ := hev
    have hsq : (2 * k + 1) * (2 * k + 1 + 8) = 8 * (t + 2 * k + 1) + 1 := by
      calc (2 * k + 1) * (2 * k + 1 + 8) = 4 * (k * (k + 1)) + 16 * k + 9 := by ring
        _ = 4 * (2 * t) + 16 * k + 9 := by rw [ht]
        _ = 8 * (t + 2 * k + 1) + 1 := by ring
    rw [hsq, add_comm (8 * _), Nat.add_mul_mod_self_left]
  have hp_mod3 : p % 3 = 2 := by
    have hne0 : p % 3 ≠ 0 := fun h0 ↦ by
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp_prime.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hne1 : p % 3 ≠ 1 := fun h1 ↦ by
      have hd : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp2_prime.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hmod9 : p * (p + 8) ≡ 2 [MOD 9] := by
    rw [Nat.ModEq]
    have h9 : p * (p + 8) % 9 = (p % 9 * (p % 9 + 8)) % 9 := by
      simp [Nat.mul_mod, Nat.add_mod]
    have hp_mod9_cases : p % 9 = 2 ∨ p % 9 = 5 ∨ p % 9 = 8 := by omega
    rw [h9]
    rcases hp_mod9_cases with h | h | h <;> simp [h]
  have h65_8 : 65 ≡ 1 [MOD 8] := by decide
  have h65_9 : 65 ≡ 2 [MOD 9] := by decide
  have hcop : Nat.Coprime 8 9 := by decide
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod8.trans h65_8.symm, hmod9.trans h65_9.symm⟩

/-- Conditional residue consequence: McCranie's conjecture implies Stephan's corrected
residue statement `n ≡ 65 [MOD 72]` for every composite jump solution `n`. -/
theorem stephanResidueConjecture_of_mcCranieConjecture (hMc : McCranieConjecture) :
    StephanResidueConjecture := by
  intro n hn
  obtain ⟨p, -, hp_quad, rfl⟩ := hMc n hn
  exact mul_add_eight_modEq_65_of_isPrimeQuadruplet hp_quad

/-- Conditional infinitude bridge: if McCranie's conjecture holds and there are infinitely many
composite jump solutions, then there are infinitely many prime quadruplets. -/
theorem primeQuadrupletsInfinite_of_mcCranieConjecture (hMc : McCranieConjecture)
    (hinf : Set.Infinite {n : ℕ | IsCompositeJumpSolution n}) :
    PrimeQuadrupletsInfinite := by
  rw [primeQuadrupletsInfinite_iff_forall]
  intro N
  obtain ⟨n, hn_sol, hn_gt⟩ := hinf.exists_gt ((N + 8) * (N + 16))
  obtain ⟨p, -, hp_quad, rfl⟩ := hMc n hn_sol
  have hp_ge : N ≤ p := by
    by_contra hlt
    push Not at hlt
    nlinarith
  exact ⟨p, hp_ge, hp_quad⟩

/-- Conversely, infinitely many prime quadruplets imply infinitely many composite jump solutions. -/
theorem infinite_isCompositeJumpSolution_of_primeQuadrupletsInfinite
    (hquad : PrimeQuadrupletsInfinite) :
    Set.Infinite {n : ℕ | IsCompositeJumpSolution n} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  rw [primeQuadrupletsInfinite_iff_forall] at hquad
  obtain ⟨p, hp_ge, hp_quad⟩ := hquad (N + 1)
  refine ⟨p * (p + 8), isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet hp_quad, ?_⟩
  nlinarith

/-! ### 4. Concrete Joint-Satisfiability and Case-Split Witnesses -/

/-- Joint non-vacuity witness for `satisfiesJumpConditions_semiprime_iff` and
`satisfiesJumpConditions_of_isSemiprime_squarefree_iff` at the smallest composite jump solution
`65 = 5 * 13`, `65 + 12 = 77 = 7 * 11`. -/
theorem semiprime_witness_65 :
    (5 : ℕ).Prime ∧ (13 : ℕ).Prime ∧ (5 : ℕ) < 13 ∧ (65 : ℕ) = 5 * 13 ∧
    (7 : ℕ).Prime ∧ (11 : ℕ).Prime ∧ (7 : ℕ) < 11 ∧ (65 : ℕ) + 12 = 7 * 11 ∧
    (65 : ℕ).IsSemiprime ∧ Squarefree (65 : ℕ) ∧
    ((65 : ℕ) + 12).IsSemiprime ∧ Squarefree ((65 : ℕ) + 12) ∧
    SatisfiesJumpConditions 65 := by
  have h5 : (5 : ℕ).Prime := by norm_num
  have h13 : (13 : ℕ).Prime := by norm_num
  have h7 : (7 : ℕ).Prime := by norm_num
  have h11 : (11 : ℕ).Prime := by norm_num
  refine ⟨h5, h13, by omega, by rfl, h7, h11, by omega, by rfl, ?_, ?_, ?_, ?_,
    isCompositeJumpSolution_65.satisfiesJumpConditions⟩
  · simpa using h5.mul_isAlmostPrime_two h13
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h5 h13).mpr (by omega), h5.squarefree, h13.squarefree⟩
  · simpa using h7.mul_isAlmostPrime_two h11
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h7 h11).mpr (by omega), h7.squarefree, h11.squarefree⟩

/-- Non-boundary joint non-vacuity witness for `satisfiesJumpConditions_semiprime_iff` and
`satisfiesJumpConditions_of_isSemiprime_squarefree_iff` at `209 = 11 * 19`,
`209 + 12 = 221 = 13 * 17` (`p = 11 > 5`). -/
theorem semiprime_witness_209 :
    (11 : ℕ).Prime ∧ (19 : ℕ).Prime ∧ (11 : ℕ) < 19 ∧ (209 : ℕ) = 11 * 19 ∧
    (13 : ℕ).Prime ∧ (17 : ℕ).Prime ∧ (13 : ℕ) < 17 ∧ (209 : ℕ) + 12 = 13 * 17 ∧
    (209 : ℕ).IsSemiprime ∧ Squarefree (209 : ℕ) ∧
    ((209 : ℕ) + 12).IsSemiprime ∧ Squarefree ((209 : ℕ) + 12) ∧
    SatisfiesJumpConditions 209 := by
  have h11 : (11 : ℕ).Prime := by norm_num
  have h19 : (19 : ℕ).Prime := by norm_num
  have h13 : (13 : ℕ).Prime := by norm_num
  have h17 : (17 : ℕ).Prime := by norm_num
  have hsol : IsCompositeJumpSolution 209 := by
    simpa using isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet isPrimeQuadruplet_11
  refine ⟨h11, h19, by omega, by rfl, h13, h17, by omega, by rfl, ?_, ?_, ?_, ?_,
    hsol.satisfiesJumpConditions⟩
  · simpa using h11.mul_isAlmostPrime_two h19
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h11 h19).mpr (by omega), h11.squarefree, h19.squarefree⟩
  · simpa using h13.mul_isAlmostPrime_two h17
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h13 h17).mpr (by omega), h13.squarefree, h17.squarefree⟩

/-- Negative squarefree-semiprime witness (`p = 2` case): both `14 = 2 * 7` and
`14 + 12 = 26 = 2 * 13` are squarefree semiprimes, yet `¬ SatisfiesJumpConditions 14`. -/
theorem semiprime_negative_witness_14 :
    (2 : ℕ).Prime ∧ (7 : ℕ).Prime ∧ (2 : ℕ) < 7 ∧ (14 : ℕ) = 2 * 7 ∧
    (2 : ℕ).Prime ∧ (13 : ℕ).Prime ∧ (2 : ℕ) < 13 ∧ (14 : ℕ) + 12 = 2 * 13 ∧
    (14 : ℕ).IsSemiprime ∧ Squarefree (14 : ℕ) ∧
    ((14 : ℕ) + 12).IsSemiprime ∧ Squarefree ((14 : ℕ) + 12) ∧
    ¬ SatisfiesJumpConditions 14 := by
  have h2 : (2 : ℕ).Prime := by norm_num
  have h7 : (7 : ℕ).Prime := by norm_num
  have h13 : (13 : ℕ).Prime := by norm_num
  refine ⟨h2, h7, by omega, by rfl, h2, h13, by omega, by rfl, ?_, ?_, ?_, ?_, by decide⟩
  · simpa using h2.mul_isAlmostPrime_two h7
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h2 h7).mpr (by omega), h2.squarefree, h7.squarefree⟩
  · simpa using h2.mul_isAlmostPrime_two h13
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h2 h13).mpr (by omega), h2.squarefree, h13.squarefree⟩

end Papers.arxiv_2606_10331
