module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayat Bensella, "A Note on Carmichael
   Numbers of the form $ N=(d+1)(3d+1)(4d+1)$", arXiv:2610.24042 (v1),
   https://arxiv.org/abs/2610.24042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
# Carmichael Numbers and Korselt's Criterion

Formalization of the foundational definitions and classical criteria recalled in Section 1 of
Hayat Bensella, *A Note on Carmichael Numbers of the form $N=(d+1)(3d+1)(4d+1)$*,
`arXiv:2610.24042v1`:

1. Definition of a Carmichael number (`Papers.«arxiv-2610.24042».IsCarmichael`), together with its
   equivalence between natural-number and integer modular congruence formulations
   (`Papers.«arxiv-2610.24042».isCarmichael_iff_intModEq`).
2. Basic structural properties of Carmichael numbers derived via Carmichael's reduced totient
   function $\lambda(N)$ (`ArithmeticFunction.carmichael`): divisibility $\lambda(N) \mid N - 1$,
   oddness, squarefreeness, and the condition $p - 1 \mid N - 1$ for every prime factor $p \mid N$.
3. Korselt's criterion (`Papers.«arxiv-2610.24042».korselt_criterion` and
   `Papers.«arxiv-2610.24042».isCarmichael_iff_korselt`), characterizing composite Carmichael
   numbers as squarefree composite integers $N > 1$ such that $p - 1 \mid N - 1$ for all primes
   $p \mid N$.
4. Specialization to products of three pairwise distinct primes
   (`Papers.«arxiv-2610.24042».isCarmichael_mul_three_primes`) and Chernick's classical
   three-prime family $(6k + 1)(12k + 1)(18k + 1)$
   (`Papers.«arxiv-2610.24042».chernick_isCarmichael`).

## Main declarations

- `Papers.«arxiv-2610.24042».IsCarmichael`: predicate asserting that $N \in \mathbb{N}$ is a
  composite Carmichael number.
- `Papers.«arxiv-2610.24042».isCarmichael_iff_intModEq`: integer congruence characterization of
  `IsCarmichael`.
- `Papers.«arxiv-2610.24042».korselt_criterion`: Korselt's criterion for composite $N > 1$.
- `Papers.«arxiv-2610.24042».isCarmichael_iff_korselt`: unguarded Korselt characterization.
- `Papers.«arxiv-2610.24042».isCarmichael_mul_three_primes`: Korselt criterion specialized to a
  product of three pairwise distinct primes.
- `Papers.«arxiv-2610.24042».chernick_isCarmichael`: Chernick's construction for
  $(6k + 1)(12k + 1)(18k + 1)$.

## Source correspondence

- `sn-article.tex`, Section 1 (Introduction, lines 60–92):
  definition of Carmichael numbers, Korselt's criterion (`\cite{Korselt1899}`), and Chernick's
  construction.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_24042

open ArithmeticFunction Nat

/-- A positive integer $N \in \mathbb{N}$ is a Carmichael number if it is composite
($1 < N$ and $N$ is not prime) and satisfies $a^{N-1} \equiv 1 \pmod N$ for every
$a \in \mathbb{N}$ coprime to $N$. -/
def IsCarmichael (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ ∀ a : ℕ, a.Coprime N → a ^ (N - 1) ≡ 1 [MOD N]

/-- Unfolding lemma for `IsCarmichael`. -/
theorem isCarmichael_def (N : ℕ) :
    IsCarmichael N ↔ 1 < N ∧ ¬ N.Prime ∧ ∀ a : ℕ, a.Coprime N → a ^ (N - 1) ≡ 1 [MOD N] :=
  Iff.rfl

/-- Equivalence between the natural-number and integer modular congruence formulations of
Carmichael numbers: $N$ is a Carmichael number if and only if $N > 1$ is composite and
$a^{N-1} \equiv 1 \pmod N$ for all $a \in \mathbb{Z}$ with $\gcd(a, N) = 1$. -/
theorem isCarmichael_iff_intModEq (N : ℕ) :
    IsCarmichael N ↔
      1 < N ∧ ¬ N.Prime ∧ ∀ a : ℤ, IsCoprime a (N : ℤ) → a ^ (N - 1) ≡ 1 [ZMOD (N : ℤ)] := by
  rw [isCarmichael_def]
  refine and_congr_right fun h1 ↦ and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hn0 : N ≠ 0 := by omega
    have hlam : carmichael N ∣ N - 1 := (carmichael_dvd_iff_forall_modEq hn0).mpr h
    obtain ⟨k, hk⟩ := hlam
    have hbase := (isLeast_carmichael_intModEq hn0).1.2 a ha
    rw [hk, pow_mul]
    simpa [one_pow] using hbase.pow k
  · have hz := h (a : ℤ) (Nat.isCoprime_iff_coprime.mpr ha)
    exact Int.natCast_modEq_iff.mp (by simpa using hz)

/-- A Carmichael number satisfies $1 < N$. -/
theorem IsCarmichael.one_lt {N : ℕ} (h : IsCarmichael N) : 1 < N :=
  h.1

/-- A Carmichael number is strictly positive. -/
theorem IsCarmichael.pos {N : ℕ} (h : IsCarmichael N) : 0 < N :=
  Nat.zero_lt_of_lt h.1

/-- A Carmichael number is nonzero. -/
theorem IsCarmichael.ne_zero {N : ℕ} (h : IsCarmichael N) : N ≠ 0 :=
  h.pos.ne'

/-- A Carmichael number is not prime. -/
theorem IsCarmichael.not_prime {N : ℕ} (h : IsCarmichael N) : ¬ N.Prime :=
  h.2.1

/-- Fermat congruence property of a Carmichael number: $a^{N-1} \equiv 1 \pmod N$ whenever
$\gcd(a, N) = 1$. -/
theorem IsCarmichael.pow_modEq_one {N a : ℕ} (h : IsCarmichael N) (ha : a.Coprime N) :
    a ^ (N - 1) ≡ 1 [MOD N] :=
  h.2.2 a ha

/-- Divisibility by Carmichael's reduced totient function: $\lambda(N) \mid N - 1$ for every
Carmichael number $N$. -/
theorem IsCarmichael.carmichael_dvd {N : ℕ} (h : IsCarmichael N) :
    carmichael N ∣ N - 1 :=
  (carmichael_dvd_iff_forall_modEq h.ne_zero).mpr h.2.2

/-- Every Carmichael number is odd. -/
theorem IsCarmichael.odd {N : ℕ} (h : IsCarmichael N) : Odd N := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have h1 := h.one_lt
  have hnp := h.not_prime
  have hn0 := h.ne_zero
  have hlam : carmichael N ∣ N - 1 := h.carmichael_dvd
  have h2mem : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have he2 : 1 ≤ N.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 h2
  by_cases hk : 2 ≤ N.factorization 2
  · have hdvd : carmichael (2 ^ N.factorization 2) ∣ N - 1 :=
      (carmichael_dvd_iff_forall_prime_pow hn0).mp hlam 2 h2mem
    rw [carmichael_prime_pow_eq Nat.prime_two he2] at hdvd
    have h2dvd_lam : 2 ∣ if (2 : ℕ) = 2 ∧ 3 ≤ N.factorization 2 then
        2 ^ (N.factorization 2 - 2) else 2 ^ (N.factorization 2 - 1) * (2 - 1) := by
      split_ifs with h3
      · exact dvd_pow_self 2 (by omega)
      · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have h2sub : 2 ∣ N - 1 := dvd_trans h2dvd_lam hdvd
    omega
  · have heq1 : N.factorization 2 = 1 := by omega
    have hne_pf : N.primeFactors ≠ {2} := by
      intro hset
      have hprod := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization, hset, Finset.prod_singleton, heq1, pow_one]
        at hprod
      exact hnp (hprod ▸ Nat.prime_two)
    obtain ⟨q, hq_mem, hq_ne2⟩ : ∃ q ∈ N.primeFactors, q ≠ 2 := by
      by_contra hall
      push Not at hall
      apply hne_pf
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨hall q, fun hq ↦ hq ▸ h2mem⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqe : 1 ≤ N.factorization q :=
      hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq_mem)
    have hdvd : carmichael (q ^ N.factorization q) ∣ N - 1 :=
      (carmichael_dvd_iff_forall_prime_pow hn0).mp hlam q hq_mem
    rw [carmichael_prime_pow_eq hqp hqe, ite_eq_right (by omega)] at hdvd
    have hq_odd : Odd q := hqp.odd_of_ne_two hq_ne2
    have h2sub_q : 2 ∣ q - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one)
    have h2sub : 2 ∣ N - 1 := dvd_trans (dvd_mul_of_dvd_right h2sub_q _) hdvd
    omega

/-- Every Carmichael number is squarefree. -/
theorem IsCarmichael.squarefree {N : ℕ} (h : IsCarmichael N) : Squarefree N := by
  have hn0 := h.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one hn0]
  intro p
  by_cases hmem : p ∈ N.primeFactors
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have he : 1 ≤ N.factorization p :=
      hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hmem)
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      subst hp2
      exact h.odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    have hdvd : carmichael (p ^ N.factorization p) ∣ N - 1 :=
      (carmichael_dvd_iff_forall_prime_pow hn0).mp h.carmichael_dvd p hmem
    rw [carmichael_prime_pow_eq hp he, ite_eq_right (by omega)] at hdvd
    by_contra hgt
    have hp_pow : p ∣ p ^ (N.factorization p - 1) := dvd_pow_self p (by omega)
    have hp_sub : p ∣ N - 1 := dvd_trans (dvd_mul_of_dvd_left hp_pow _) hdvd
    have hp_N : p ∣ N := Nat.dvd_of_mem_primeFactors hmem
    have h1 := h.one_lt
    have hp_one : p ∣ 1 := by
      have := Nat.dvd_sub hp_N hp_sub
      rwa [Nat.sub_sub_self (by omega)] at this
    exact hp.not_dvd_one hp_one
  · rw [N.factorization.notMem_support_iff.mp hmem]
    exact zero_le_one

/-- For every Carmichael number $N$ and every prime divisor $p \mid N$, $p - 1$ divides $N - 1$. -/
theorem IsCarmichael.sub_one_dvd_sub_one {N p : ℕ} (h : IsCarmichael N) (hp : p.Prime)
    (hpN : p ∣ N) : p - 1 ∣ N - 1 := by
  have hn0 := h.ne_zero
  have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, hn0⟩
  have he : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hn0 hpN
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    subst hp2
    exact h.odd.not_two_dvd_nat hpN
  have hdvd : carmichael (p ^ N.factorization p) ∣ N - 1 :=
    (carmichael_dvd_iff_forall_prime_pow hn0).mp h.carmichael_dvd p hmem
  rw [carmichael_prime_pow_eq hp he, ite_eq_right (by omega)] at hdvd
  exact dvd_trans (dvd_mul_left (p - 1) _) hdvd

/-- **Korselt's criterion**: a composite integer $N > 1$ is a Carmichael number if and only if
$N$ is squarefree and $p - 1 \mid N - 1$ for every prime divisor $p$ of $N$. -/
theorem korselt_criterion {N : ℕ} (hcomp : 1 < N ∧ ¬ N.Prime) :
    IsCarmichael N ↔ Squarefree N ∧ ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1 := by
  refine ⟨fun h ↦ ⟨h.squarefree, fun p hp hpN ↦ h.sub_one_dvd_sub_one hp hpN⟩, ?_⟩
  rintro ⟨hsq, hdvd⟩
  refine ⟨hcomp.1, hcomp.2, ?_⟩
  have hn0 : N ≠ 0 := by omega
  rw [← carmichael_dvd_iff_forall_modEq hn0, carmichael_dvd_iff_forall_prime_pow hn0]
  intro p hmem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hmem
  have hle : N.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn0).mp hsq p
  have hge : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hn0 hpN
  have heq : N.factorization p = 1 := le_antisymm hle hge
  rw [heq, pow_one]
  have hcp : carmichael (p ^ 1) = p - 1 := by
    rw [carmichael_prime_pow_eq hp le_rfl]
    simp
  rw [pow_one] at hcp
  rw [hcp]
  exact hdvd p hp hpN

/-- Unguarded Korselt characterization: $N \in \mathbb{N}$ is a Carmichael number if and only if
$1 < N$, $N$ is not prime, $N$ is squarefree, and $p - 1 \mid N - 1$ for every prime $p \mid N$. -/
theorem isCarmichael_iff_korselt (N : ℕ) :
    IsCarmichael N ↔
      1 < N ∧ ¬ N.Prime ∧ Squarefree N ∧ ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1 := by
  by_cases hcomp : 1 < N ∧ ¬ N.Prime
  · rw [korselt_criterion hcomp]
    tauto
  · constructor
    · intro h
      exact False.elim (hcomp ⟨h.one_lt, h.not_prime⟩)
    · rintro ⟨h1, hnp, _⟩
      exact False.elim (hcomp ⟨h1, hnp⟩)

/-- Specialization of Korselt's criterion to a product of three pairwise distinct primes
$p_1, p_2, p_3$: their product $p_1 p_2 p_3$ is a Carmichael number if and only if
$p_i - 1 \mid p_1 p_2 p_3 - 1$ for $i = 1, 2, 3$. -/
theorem isCarmichael_mul_three_primes {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    IsCarmichael (p₁ * p₂ * p₃) ↔
      (p₁ - 1 ∣ p₁ * p₂ * p₃ - 1) ∧
      (p₂ - 1 ∣ p₁ * p₂ * p₃ - 1) ∧
      (p₃ - 1 ∣ p₁ * p₂ * p₃ - 1) := by
  have h12_gt : 1 < p₁ * p₂ := one_lt_mul hp₁.one_le hp₂.one_lt
  have h1_lt : 1 < p₁ * p₂ * p₃ := one_lt_mul (le_of_lt h12_gt) hp₃.one_lt
  have hnot_prime : ¬ (p₁ * p₂ * p₃).Prime :=
    Nat.not_prime_mul (ne_of_gt h12_gt) hp₃.ne_one
  have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h12
  have hcop13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr h13
  have hcop23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr h23
  have hsq : Squarefree (p₁ * p₂ * p₃) := by
    rw [Nat.squarefree_mul (hcop13.mul_left hcop23)]
    refine ⟨?_, hp₃.squarefree⟩
    rw [Nat.squarefree_mul hcop12]
    exact ⟨hp₁.squarefree, hp₂.squarefree⟩
  rw [korselt_criterion ⟨h1_lt, hnot_prime⟩]
  refine ⟨fun ⟨_, hdvd⟩ ↦ ⟨hdvd p₁ hp₁ ?_, hdvd p₂ hp₂ ?_, hdvd p₃ hp₃ ?_⟩, ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) p₃
  · exact dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) p₃
  · exact dvd_mul_left p₃ (p₁ * p₂)
  · rintro ⟨hd1, hd2, hd3⟩
    refine ⟨hsq, fun p hp hpN ↦ ?_⟩
    rcases hp.dvd_mul.mp hpN with hp12 | hp3
    · rcases hp.dvd_mul.mp hp12 with hp1 | hp2
      · rw [← (hp₁.dvd_iff_eq hp.ne_one).mp hp1]
        exact hd1
      · rw [← (hp₂.dvd_iff_eq hp.ne_one).mp hp2]
        exact hd2
    · rw [← (hp₃.dvd_iff_eq hp.ne_one).mp hp3]
      exact hd3

/-- **Chernick's construction**: for any positive integer $k \ge 1$ such that $6k + 1$, $12k + 1$,
and $18k + 1$ are all prime, their product $(6k + 1)(12k + 1)(18k + 1)$ is a Carmichael number. -/
theorem chernick_isCarmichael {k : ℕ} (hk : 1 ≤ k)
    (hp1 : (6 * k + 1).Prime) (hp2 : (12 * k + 1).Prime) (hp3 : (18 * k + 1).Prime) :
    IsCarmichael ((6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
  rw [isCarmichael_mul_three_primes hp1 hp2 hp3 (by omega) (by omega) (by omega)]
  have hsub : (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 =
      36 * k * (36 * k ^ 2 + 11 * k + 1) := by
    have hprod : (6 * k + 1) * (12 * k + 1) * (18 * k + 1) =
        36 * k * (36 * k ^ 2 + 11 * k + 1) + 1 := by ring
    omega
  rw [hsub]
  simp only [Nat.add_sub_cancel]
  refine ⟨⟨6 * (36 * k ^ 2 + 11 * k + 1), by ring⟩,
    ⟨3 * (36 * k ^ 2 + 11 * k + 1), by ring⟩,
    ⟨2 * (36 * k ^ 2 + 11 * k + 1), by ring⟩⟩

end Papers.arxiv_2610_24042
