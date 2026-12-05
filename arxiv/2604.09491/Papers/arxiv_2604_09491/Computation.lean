module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "Graph Energy Maximisation
   for Integral Circulant Graphs of Order $n = p^2q^3$", arXiv:2604.09491,
   https://arxiv.org/abs/2604.09491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntegralCirculantSpectrum
public import Papers.arxiv_2604_09491.Defs
public import Papers.arxiv_2604_09491.ClosedFormEnergy
public import Papers.arxiv_2604_09491.KroneckerFactorisation
public import Papers.arxiv_2604_09491.Universality

/-!
# Computational Verification up to `n ≤ 10^8` and Table 2 Count Discrepancies

This module formalizes Proposition 1.4 (`prop:computation`) and the computational summary in
Table 2 (`tab:computation`) of `arXiv:2604.09491` for distinct odd primes `(p, q)` with
`p^2 q^3 ≤ 10^8`:

1. **Exact prime-pair enumeration**: defines `oddPrimePairs10e8` via a disjoint `20`-rectangle
   covering `[3, 1924] × [3, 223]`, proves its complete characterization
   `mem_oddPrimePairs10e8_iff`, and computes exact cardinalities `891` ordered pairs / distinct
   orders `p^2 q^3`, `710` unordered pairs `{p, q}`, `1,823,877 = 891 * 2047` total divisor-set
   comparisons, and largest prime `1913`.
2. **Repaired `prop:computation`**: proves `universality`, closed-form energy, and Kronecker
   factorization across all `891` pairs (`710` unordered pairs) up to `10^8`.
3. **Table 2 / Proposition 1.4 discrepancy proofs**: proves that restricting to primes `≤ 467`
   yields the paper's `618` ordered / `437` unordered counts (`1,265,046` comparisons), while
   explicit witnesses `(479, 3)` and `(1913, 3)` satisfy `p^2 q^3 ≤ 10^8` with `467 < p`,
   accounting for all `273` omitted pairs.

## Main declarations

* `Papers.arxiv_2604_09491.oddPrimePairs10e8`,
  `Papers.arxiv_2604_09491.mem_oddPrimePairs10e8_iff`,
  `Papers.arxiv_2604_09491.card_oddPrimePairs10e8`: exact enumeration of all `891` ordered pairs
  of distinct odd primes with `p^2 q^3 ≤ 10^8`.
* `Papers.arxiv_2604_09491.oddPrimeOrders10e8`,
  `Papers.arxiv_2604_09491.card_oddPrimeOrders10e8`: injectivity of `(p, q) ↦ p^2 q^3` and
  exact count `891` of distinct orders `n ≤ 10^8`.
* `Papers.arxiv_2604_09491.unorderedOddPrimePairs10e8`,
  `Papers.arxiv_2604_09491.card_unorderedOddPrimePairs10e8`: exact count `710` of unordered
  pairs `{p, q}`.
* `Papers.arxiv_2604_09491.proposition_computation`: computational verification theorem over
  all `p^2 q^3 ≤ 10^8`.
* `Papers.arxiv_2604_09491.erratum_479_3_counterexample`,
  `Papers.arxiv_2604_09491.erratum_1913_3_counterexample`,
  `Papers.arxiv_2604_09491.erratum_1913_is_largest`,
  `Papers.arxiv_2604_09491.erratum_count_discrepancy`: formal counterexamples and exact
  discrepancy counts for `README.md#formalization-notes`.

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* `\label{prop:computation}`: `proposition_computation`,
  `card_oddPrimePairs10e8`, `card_oddPrimeOrders10e8`, `card_unorderedOddPrimePairs10e8`.

## Formalization Notes

Proposition 1.4 (`prop:computation`), Table 2 (`tab:computation`), and Section 5 (`sec:conclusion`)
state `618` tested orders, `437` distinct prime pairs, largest prime `467`, and `1,265,046` total
comparisons over `p^2 q^3 ≤ 10^8`. Restricting both primes to `≤ 467` reproduces `(618, 437)`,
whereas the full set with `p^2 q^3 ≤ 10^8` has `891` orders / ordered pairs, `710` unordered pairs,
`1,823,877` comparisons, and largest prime `1913`. See `README.md#formalization-notes` and
`erratum_*` below.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2604_09491

/-! ### 1. Exact Definition and Partitioned Enumeration of `p^2 q^3 ≤ 10^8` -/

private def smallPrimes43 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isPrimeLt1925 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes43.all fun d ↦ d == n || n % d != 0

private lemma smallPrimes43_prime : ∀ d ∈ smallPrimes43, d.Prime := by
  intro d hd
  simp only [smallPrimes43, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_le_43_mem_smallPrimes43 {p : ℕ} (hp : p.Prime) (hp43 : p ≤ 43) :
    p ∈ smallPrimes43 := by
  have h : ∀ n ∈ Finset.Icc 2 43, n.Prime → n ∈ smallPrimes43 := by decide
  exact h p (Finset.mem_Icc.mpr ⟨hp.two_le, hp43⟩) hp

private lemma isPrimeLt1925_iff {n : ℕ} (hn : n < 1925) :
    isPrimeLt1925 n = true ↔ n.Prime := by
  simp only [isPrimeLt1925, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hn2, hall⟩
    by_contra hnot
    have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
    have hle43 : n.minFac ≤ 43 := by
      by_contra! hgt
      have h44 : 44 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hgt 2
      omega
    have hlt_n : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega))
      (fun heq ↦ hnot (heq ▸ hmf))
    have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases hall n.minFac (prime_le_43_mem_smallPrimes43 hmf hle43) with heq | hne
    · exact hlt_n.ne heq
    · simp [hmod] at hne
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hmod : n % d = 0
    · left
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (smallPrimes43_prime d hd).ne_one
    · right
      exact bne_iff_ne.mpr hmod

private def chunkLoFun (n : ℕ) : ℕ :=
  match n with
  | 0 => 3 | 1 => 3 | 2 => 5 | 3 => 11 | 4 => 14 | 5 => 32 | 6 => 60 | 7 => 120 | 8 => 224
  | 9 => 370 | 10 => 520 | 11 => 660 | 12 => 800 | 13 => 950 | 14 => 1100 | 15 => 1250
  | 16 => 1400 | 17 => 1540 | 18 => 1680 | _ => 1800

private def chunkHiFun (n : ℕ) : ℕ :=
  match n with
  | 0 => 5 | 1 => 5 | 2 => 11 | 3 => 14 | 4 => 32 | 5 => 60 | 6 => 120 | 7 => 224 | 8 => 370
  | 9 => 520 | 10 => 660 | 11 => 800 | 12 => 950 | 13 => 1100 | 14 => 1250 | 15 => 1400
  | 16 => 1540 | 17 => 1680 | 18 => 1800 | _ => 1925

private def chunkLo (i : Fin 20) : ℕ := chunkLoFun i.val

private def chunkHi (i : Fin 20) : ℕ := chunkHiFun i.val

private def chunkQLo (i : Fin 20) : ℕ :=
  match i.val with
  | 1 => 114
  | _ => 3

private def chunkQHi (i : Fin 20) : ℕ :=
  match i.val with
  | 0 => 114 | 1 => 224 | 2 => 159 | 3 => 94 | 4 => 80 | 5 => 47 | 6 => 31 | 7 => 20 | 8 => 13
  | _ => 10

private def pPrimeChunk (i : Fin 20) : Finset ℕ :=
  (Finset.Ico (chunkLo i) (chunkHi i)).filter fun p ↦ isPrimeLt1925 p

private def qPrimeChunk (i : Fin 20) : Finset ℕ :=
  (Finset.Ico (chunkQLo i) (chunkQHi i)).filter fun q ↦ isPrimeLt1925 q

private def oddPrimePairChunk (i : Fin 20) : Finset (ℕ × ℕ) :=
  (pPrimeChunk i ×ˢ qPrimeChunk i).filter fun x ↦ x.1 ≠ x.2 ∧ x.1 ^ 2 * x.2 ^ 3 ≤ 10 ^ 8

/-- All ordered pairs `(p, q)` of distinct odd primes satisfying `p ^ 2 * q ^ 3 ≤ 10 ^ 8`. -/
def oddPrimePairs10e8 : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin 20)).biUnion oddPrimePairChunk

private lemma p_lt_1925_of_bound {p q : ℕ} (hq3 : 3 ≤ q) (hle : p ^ 2 * q ^ 3 ≤ 10 ^ 8) :
    p < 1925 := by
  by_contra! hp
  have hp2 : 1925 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hq3' : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq3 3
  have hmul : 1925 ^ 2 * 3 ^ 3 ≤ p ^ 2 * q ^ 3 := Nat.mul_le_mul hp2 hq3'
  omega

private lemma q_lt_224_of_bound {p q : ℕ} (hp3 : 3 ≤ p) (hle : p ^ 2 * q ^ 3 ≤ 10 ^ 8) :
    q < 224 := by
  by_contra! hq
  have hp2 : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
  have hq3 : 224 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
  have hmul : 3 ^ 2 * 224 ^ 3 ≤ p ^ 2 * q ^ 3 := Nat.mul_le_mul hp2 hq3
  omega

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  omega

private lemma chunk_cover {p q : ℕ} (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hle : p ^ 2 * q ^ 3 ≤ 10 ^ 8) :
    ∃ i : Fin 20, chunkLo i ≤ p ∧ p < chunkHi i ∧ chunkQLo i ≤ q ∧ q < chunkQHi i := by
  have hp_lt := p_lt_1925_of_bound hq3 hle
  have hq_lt := q_lt_224_of_bound hp3 hle
  by_cases h0 : p < 5
  · by_cases hq0 : q < 114
    · exact ⟨0, by rw [show chunkLo 0 = 3 from rfl]; exact hp3,
        by rw [show chunkHi 0 = 5 from rfl]; exact h0,
        by rw [show chunkQLo 0 = 3 from rfl]; exact hq3,
        by rw [show chunkQHi 0 = 114 from rfl]; exact hq0⟩
    · exact ⟨1, by rw [show chunkLo 1 = 3 from rfl]; exact hp3,
        by rw [show chunkHi 1 = 5 from rfl]; exact h0,
        by rw [show chunkQLo 1 = 114 from rfl]; omega,
        by rw [show chunkQHi 1 = 224 from rfl]; exact hq_lt⟩
  have check_hi : ∀ i : Fin 20, i.val ≥ 2 → chunkLo i ≤ p → p ^ 2 * q ^ 3 ≤ 10 ^ 8 →
      q < chunkQHi i := by
    intro i hi2 hlo hle'
    by_contra! hq'
    have hpow3 : (chunkQHi i) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq' 3
    have hpow2 : (chunkLo i) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hlo 2
    have hprod : (chunkLo i) ^ 2 * (chunkQHi i) ^ 3 ≤ p ^ 2 * q ^ 3 := Nat.mul_le_mul hpow2 hpow3
    have hbig : ∀ k : Fin 20, k.val ≥ 2 → 10 ^ 8 < (chunkLo k) ^ 2 * (chunkQHi k) ^ 3 := by
      decide
    have := hbig i hi2
    omega
  by_cases h2 : p < 11
  · exact ⟨2, by rw [show chunkLo 2 = 5 from rfl]; omega,
      by rw [show chunkHi 2 = 11 from rfl]; exact h2,
      by rw [show chunkQLo 2 = 3 from rfl]; exact hq3,
      check_hi 2 (by decide) (by rw [show chunkLo 2 = 5 from rfl]; omega) hle⟩
  by_cases h3 : p < 14
  · exact ⟨3, by rw [show chunkLo 3 = 11 from rfl]; omega,
      by rw [show chunkHi 3 = 14 from rfl]; exact h3,
      by rw [show chunkQLo 3 = 3 from rfl]; exact hq3,
      check_hi 3 (by decide) (by rw [show chunkLo 3 = 11 from rfl]; omega) hle⟩
  by_cases h4 : p < 32
  · exact ⟨4, by rw [show chunkLo 4 = 14 from rfl]; omega,
      by rw [show chunkHi 4 = 32 from rfl]; exact h4,
      by rw [show chunkQLo 4 = 3 from rfl]; exact hq3,
      check_hi 4 (by decide) (by rw [show chunkLo 4 = 14 from rfl]; omega) hle⟩
  by_cases h5 : p < 60
  · exact ⟨5, by rw [show chunkLo 5 = 32 from rfl]; omega,
      by rw [show chunkHi 5 = 60 from rfl]; exact h5,
      by rw [show chunkQLo 5 = 3 from rfl]; exact hq3,
      check_hi 5 (by decide) (by rw [show chunkLo 5 = 32 from rfl]; omega) hle⟩
  by_cases h6 : p < 120
  · exact ⟨6, by rw [show chunkLo 6 = 60 from rfl]; omega,
      by rw [show chunkHi 6 = 120 from rfl]; exact h6,
      by rw [show chunkQLo 6 = 3 from rfl]; exact hq3,
      check_hi 6 (by decide) (by rw [show chunkLo 6 = 60 from rfl]; omega) hle⟩
  by_cases h7 : p < 224
  · exact ⟨7, by rw [show chunkLo 7 = 120 from rfl]; omega,
      by rw [show chunkHi 7 = 224 from rfl]; exact h7,
      by rw [show chunkQLo 7 = 3 from rfl]; exact hq3,
      check_hi 7 (by decide) (by rw [show chunkLo 7 = 120 from rfl]; omega) hle⟩
  by_cases h8 : p < 370
  · exact ⟨8, by rw [show chunkLo 8 = 224 from rfl]; omega,
      by rw [show chunkHi 8 = 370 from rfl]; exact h8,
      by rw [show chunkQLo 8 = 3 from rfl]; exact hq3,
      check_hi 8 (by decide) (by rw [show chunkLo 8 = 224 from rfl]; omega) hle⟩
  by_cases h9 : p < 520
  · exact ⟨9, by rw [show chunkLo 9 = 370 from rfl]; omega,
      by rw [show chunkHi 9 = 520 from rfl]; exact h9,
      by rw [show chunkQLo 9 = 3 from rfl]; exact hq3,
      check_hi 9 (by decide) (by rw [show chunkLo 9 = 370 from rfl]; omega) hle⟩
  by_cases h10 : p < 660
  · exact ⟨10, by rw [show chunkLo 10 = 520 from rfl]; omega,
      by rw [show chunkHi 10 = 660 from rfl]; exact h10,
      by rw [show chunkQLo 10 = 3 from rfl]; exact hq3,
      check_hi 10 (by decide) (by rw [show chunkLo 10 = 520 from rfl]; omega) hle⟩
  by_cases h11 : p < 800
  · exact ⟨11, by rw [show chunkLo 11 = 660 from rfl]; omega,
      by rw [show chunkHi 11 = 800 from rfl]; exact h11,
      by rw [show chunkQLo 11 = 3 from rfl]; exact hq3,
      check_hi 11 (by decide) (by rw [show chunkLo 11 = 660 from rfl]; omega) hle⟩
  by_cases h12 : p < 950
  · exact ⟨12, by rw [show chunkLo 12 = 800 from rfl]; omega,
      by rw [show chunkHi 12 = 950 from rfl]; exact h12,
      by rw [show chunkQLo 12 = 3 from rfl]; exact hq3,
      check_hi 12 (by decide) (by rw [show chunkLo 12 = 800 from rfl]; omega) hle⟩
  by_cases h13 : p < 1100
  · exact ⟨13, by rw [show chunkLo 13 = 950 from rfl]; omega,
      by rw [show chunkHi 13 = 1100 from rfl]; exact h13,
      by rw [show chunkQLo 13 = 3 from rfl]; exact hq3,
      check_hi 13 (by decide) (by rw [show chunkLo 13 = 950 from rfl]; omega) hle⟩
  by_cases h14 : p < 1250
  · exact ⟨14, by rw [show chunkLo 14 = 1100 from rfl]; omega,
      by rw [show chunkHi 14 = 1250 from rfl]; exact h14,
      by rw [show chunkQLo 14 = 3 from rfl]; exact hq3,
      check_hi 14 (by decide) (by rw [show chunkLo 14 = 1100 from rfl]; omega) hle⟩
  by_cases h15 : p < 1400
  · exact ⟨15, by rw [show chunkLo 15 = 1250 from rfl]; omega,
      by rw [show chunkHi 15 = 1400 from rfl]; exact h15,
      by rw [show chunkQLo 15 = 3 from rfl]; exact hq3,
      check_hi 15 (by decide) (by rw [show chunkLo 15 = 1250 from rfl]; omega) hle⟩
  by_cases h16 : p < 1540
  · exact ⟨16, by rw [show chunkLo 16 = 1400 from rfl]; omega,
      by rw [show chunkHi 16 = 1540 from rfl]; exact h16,
      by rw [show chunkQLo 16 = 3 from rfl]; exact hq3,
      check_hi 16 (by decide) (by rw [show chunkLo 16 = 1400 from rfl]; omega) hle⟩
  by_cases h17 : p < 1680
  · exact ⟨17, by rw [show chunkLo 17 = 1540 from rfl]; omega,
      by rw [show chunkHi 17 = 1680 from rfl]; exact h17,
      by rw [show chunkQLo 17 = 3 from rfl]; exact hq3,
      check_hi 17 (by decide) (by rw [show chunkLo 17 = 1540 from rfl]; omega) hle⟩
  by_cases h18 : p < 1800
  · exact ⟨18, by rw [show chunkLo 18 = 1680 from rfl]; omega,
      by rw [show chunkHi 18 = 1800 from rfl]; exact h18,
      by rw [show chunkQLo 18 = 3 from rfl]; exact hq3,
      check_hi 18 (by decide) (by rw [show chunkLo 18 = 1680 from rfl]; omega) hle⟩
  exact ⟨19, by rw [show chunkLo 19 = 1800 from rfl]; omega,
    by rw [show chunkHi 19 = 1925 from rfl]; exact hp_lt,
    by rw [show chunkQLo 19 = 3 from rfl]; exact hq3,
    check_hi 19 (by decide) (by rw [show chunkLo 19 = 1800 from rfl]; omega) hle⟩

private lemma chunkBounds (i : Fin 20) :
    3 ≤ chunkLo i ∧ chunkHi i ≤ 1925 ∧ 3 ≤ chunkQLo i ∧ chunkQHi i ≤ 224 := by
  fin_cases i <;> decide

/-- Exact membership characterization for `oddPrimePairs10e8`: `(p, q) ∈ oddPrimePairs10e8` iff
`p, q` are distinct odd primes with `p ^ 2 * q ^ 3 ≤ 10 ^ 8`. -/
theorem mem_oddPrimePairs10e8_iff {p q : ℕ} :
    (p, q) ∈ oddPrimePairs10e8 ↔
      p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 * q ^ 3 ≤ 10 ^ 8 := by
  simp only [oddPrimePairs10e8, Finset.mem_biUnion, Finset.mem_univ, true_and,
    oddPrimePairChunk, Finset.mem_filter, Finset.mem_product, pPrimeChunk, qPrimeChunk,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨⟨⟨hlo, hhi⟩, hpb⟩, ⟨hqlo, hqhi⟩, hqb⟩, hpq, hle⟩
    obtain ⟨h3lo, hhi1925, h3qlo, hqhi224⟩ := chunkBounds i
    have hp1925 : p < 1925 := lt_of_lt_of_le hhi hhi1925
    have hq1925 : q < 1925 := lt_of_lt_of_le hqhi (hqhi224.trans (by decide))
    have hp : p.Prime := (isPrimeLt1925_iff hp1925).mp hpb
    have hq : q.Prime := (isPrimeLt1925_iff hq1925).mp hqb
    exact ⟨hp, hq, by omega, by omega, hpq, hle⟩
  · rintro ⟨hp, hq, hp2, hq2, hpq, hle⟩
    have hp3 := odd_prime_ge_three hp hp2
    have hq3 := odd_prime_ge_three hq hq2
    obtain ⟨i, hlo, hhi, hqlo, hqhi⟩ := chunk_cover hp3 hq3 hle
    obtain ⟨_, hhi1925, _, hqhi224⟩ := chunkBounds i
    have hpb : isPrimeLt1925 p = true :=
      (isPrimeLt1925_iff (lt_of_lt_of_le hhi hhi1925)).mpr hp
    have hqb : isPrimeLt1925 q = true :=
      (isPrimeLt1925_iff (lt_of_lt_of_le hqhi (hqhi224.trans (by decide)))).mpr hq
    exact ⟨i, ⟨⟨⟨hlo, hhi⟩, hpb⟩, ⟨hqlo, hqhi⟩, hqb⟩, hpq, hle⟩

private lemma chunkHi_le_chunkLo_of_lt {i j : Fin 20} (hij : i < j)
    (hne01 : ¬ (i.val = 0 ∧ j.val = 1)) : chunkHi i ≤ chunkLo j := by
  have hstep : ∀ k ∈ Finset.Ico 1 19, chunkHiFun k ≤ chunkLoFun (k + 1) := by decide
  have hlo_step : ∀ k ∈ Finset.Ico 1 19, chunkLoFun k ≤ chunkLoFun (k + 1) := by decide
  have hlo_add : ∀ a d : ℕ, 1 ≤ a → a + d < 20 → chunkLoFun a ≤ chunkLoFun (a + d) := by
    intro a d ha1 hd
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (ih (by omega)).trans (hlo_step (a + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hlo_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b < 20 → chunkLoFun a ≤ chunkLoFun b := by
    intro a b ha1 hab hb
    rw [show b = a + (b - a) from (Nat.add_sub_cancel' hab).symm]
    exact hlo_add a (b - a) ha1 (by omega)
  simp only [chunkHi, chunkLo]
  by_cases hi0 : i.val = 0
  · have hj2 : 2 ≤ j.val := by
      have : j.val ≠ 1 := fun h1 ↦ hne01 ⟨hi0, h1⟩
      have hlt : i.val < j.val := hij
      omega
    rw [hi0, show chunkHiFun 0 = chunkLoFun 2 from rfl]
    exact hlo_mono 2 j.val (by decide) hj2 j.isLt
  · have hlt : i.val < j.val := hij
    have hi_mem : i.val ∈ Finset.Ico 1 19 := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact (hstep i.val hi_mem).trans (hlo_mono (i.val + 1) j.val (by omega) hlt j.isLt)

private lemma oddPrimePairChunk_disjoint :
    (Set.univ : Set (Fin 20)).PairwiseDisjoint oddPrimePairChunk := by
  intro i _ j _ hij
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro ⟨p, q⟩ hpi hpj
  simp only [oddPrimePairChunk, Finset.mem_filter, Finset.mem_product, pPrimeChunk, qPrimeChunk,
    Finset.mem_Ico] at hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · by_cases h01 : i.val = 0 ∧ j.val = 1
    · have hi0 : i = 0 := Fin.ext h01.1
      have hj1 : j = 1 := Fin.ext h01.2
      rw [hi0, show chunkQHi 0 = 114 from rfl] at hpi
      rw [hj1, show chunkQLo 1 = 114 from rfl] at hpj
      omega
    · have hbound := chunkHi_le_chunkLo_of_lt hlt h01
      omega
  · by_cases h10 : j.val = 0 ∧ i.val = 1
    · have hj0 : j = 0 := Fin.ext h10.1
      have hi1 : i = 1 := Fin.ext h10.2
      rw [hj0, show chunkQHi 0 = 114 from rfl] at hpj
      rw [hi1, show chunkQLo 1 = 114 from rfl] at hpi
      omega
    · have hbound := chunkHi_le_chunkLo_of_lt hgt h10
      omega

private def expectedAllCard (i : Fin 20) : ℕ :=
  match i.val with
  | 0 => 28 | 1 => 18 | 2 => 63 | 3 => 43 | 4 => 73 | 5 => 62 | 6 => 99 | 7 => 93 | 8 => 85
  | 9 => 72 | 10 => 48 | 11 => 38 | 12 => 37 | 13 => 23 | 14 => 20 | 15 => 18 | 16 => 20
  | 17 => 21 | 18 => 15 | _ => 15

private lemma chunk_card_eq (i : Fin 20) :
    (oddPrimePairChunk i).card = expectedAllCard i := by
  fin_cases i <;> decide

/-- Exact cardinality of `oddPrimePairs10e8`: there are `891` ordered pairs `(p, q)` of distinct
odd primes with `p ^ 2 * q ^ 3 ≤ 10 ^ 8`. -/
theorem card_oddPrimePairs10e8 : oddPrimePairs10e8.card = 891 := by
  rw [oddPrimePairs10e8,
    Finset.card_biUnion (fun i _ j _ hij ↦ oddPrimePairChunk_disjoint trivial trivial hij)]
  simp_rw [chunk_card_eq]
  decide

/-! ### 2. Distinct Orders `n = p^2 q^3` and Unordered Prime Pairs `{p, q}` -/

/-- The finite set of all integers `n = p ^ 2 * q ^ 3 ≤ 10 ^ 8` for distinct odd primes `p, q`. -/
def oddPrimeOrders10e8 : Finset ℕ :=
  oddPrimePairs10e8.image fun x ↦ x.1 ^ 2 * x.2 ^ 3

/-- Membership characterization for `oddPrimeOrders10e8`. -/
theorem mem_oddPrimeOrders10e8_iff {n : ℕ} :
    n ∈ oddPrimeOrders10e8 ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
        n = p ^ 2 * q ^ 3 ∧ n ≤ 10 ^ 8 := by
  simp only [oddPrimeOrders10e8, Finset.mem_image, Prod.exists, mem_oddPrimePairs10e8_iff]
  constructor
  · rintro ⟨p, q, ⟨hp, hq, hp2, hq2, hpq, hle⟩, rfl⟩
    exact ⟨p, q, hp, hq, hp2, hq2, hpq, rfl, hle⟩
  · rintro ⟨p, q, hp, hq, hp2, hq2, hpq, rfl, hle⟩
    exact ⟨p, q, ⟨hp, hq, hp2, hq2, hpq, hle⟩, rfl⟩

private lemma p2q3_inj_on_distinct_primes {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hpq₁ : p₁ ≠ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hpq₂ : p₂ ≠ q₂)
    (heq : p₁ ^ 2 * q₁ ^ 3 = p₂ ^ 2 * q₂ ^ 3) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hfac := congrArg Nat.factorization heq
  have hp1_val := congrArg (fun f : ℕ →₀ ℕ ↦ f p₁) hfac
  simp only [Nat.factorization_mul (pow_ne_zero 2 hp₁.ne_zero) (pow_ne_zero 3 hq₁.ne_zero),
    Nat.factorization_mul (pow_ne_zero 2 hp₂.ne_zero) (pow_ne_zero 3 hq₂.ne_zero),
    Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hp₁.factorization_self] at hp1_val
  have hp1_q1 : q₁.factorization p₁ = 0 := by
    rw [hq₁.factorization, Finsupp.single_apply, ite_eq_right_iff]
    intro h
    exact absurd h.symm hpq₁
  rw [hp1_q1, mul_one, mul_zero, add_zero] at hp1_val
  by_cases hp12 : p₁ = p₂
  · refine ⟨hp12, ?_⟩
    subst hp12
    have hqpow : q₁ ^ 3 = q₂ ^ 3 := Nat.mul_left_cancel (pow_pos hp₁.pos 2) heq
    exact Nat.pow_left_injective (by decide : 3 ≠ 0) hqpow
  · have hfp2 : p₂.factorization p₁ = 0 := by
      rw [hp₂.factorization, Finsupp.single_apply, ite_eq_right_iff]
      intro h
      exact absurd h.symm hp12
    rw [hfp2, mul_zero, zero_add] at hp1_val
    by_cases hp1q2 : p₁ = q₂
    · subst hp1q2
      rw [hq₂.factorization_self, mul_one] at hp1_val
      omega
    · have hfq2 : q₂.factorization p₁ = 0 := by
        rw [hq₂.factorization, Finsupp.single_apply, ite_eq_right_iff]
        intro h
        exact absurd h.symm hp1q2
      rw [hfq2, mul_zero] at hp1_val
      omega

/-- There are `891` distinct orders `n = p ^ 2 * q ^ 3 ≤ 10 ^ 8` for distinct odd primes `p, q`. -/
theorem card_oddPrimeOrders10e8 : oddPrimeOrders10e8.card = 891 := by
  rw [oddPrimeOrders10e8, Finset.card_image_of_injOn]
  · exact card_oddPrimePairs10e8
  · intro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
    rw [Finset.mem_coe, mem_oddPrimePairs10e8_iff] at h₁ h₂
    have hpair := p2q3_inj_on_distinct_primes h₁.1 h₁.2.1 h₁.2.2.2.2.1
      h₂.1 h₂.2.1 h₂.2.2.2.2.1 heq
    exact Prod.ext hpair.1 hpair.2

/-- All unordered pairs `{p, q}` of distinct odd primes appearing in `oddPrimePairs10e8`. -/
def unorderedOddPrimePairs10e8 : Finset (Finset ℕ) :=
  oddPrimePairs10e8.image fun x ↦ ({x.1, x.2} : Finset ℕ)

private lemma lt_p2q3_swap {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    b ^ 2 * a ^ 3 < a ^ 2 * b ^ 3 := by
  have h1 : 0 < a ^ 2 * b ^ 2 := mul_pos (pow_pos ha 2) (pow_pos (ha.trans hab) 2)
  calc b ^ 2 * a ^ 3 = (a ^ 2 * b ^ 2) * a := by ring
    _ < (a ^ 2 * b ^ 2) * b := Nat.mul_lt_mul_of_pos_left hab h1
    _ = a ^ 2 * b ^ 3 := by ring

private def expectedGtCard (i : Fin 20) : ℕ :=
  match i.val with
  | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 7 | 4 => 35 | 5 => 61 | 6 => 99 | 7 => 93 | 8 => 85
  | 9 => 72 | 10 => 48 | 11 => 38 | 12 => 37 | 13 => 23 | 14 => 20 | 15 => 18 | 16 => 20
  | 17 => 21 | 18 => 15 | _ => 15

private lemma chunk_gt_card_eq (i : Fin 20) :
    ((oddPrimePairChunk i).filter fun x ↦ x.2 < x.1).card = expectedGtCard i := by
  fin_cases i <;> decide

private lemma card_oddPrimePairs10e8_filter_gt :
    (oddPrimePairs10e8.filter fun x ↦ x.2 < x.1).card = 710 := by
  rw [oddPrimePairs10e8, Finset.filter_biUnion,
    Finset.card_biUnion (fun i _ j _ hij ↦
      (oddPrimePairChunk_disjoint trivial trivial hij).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [chunk_gt_card_eq]
  decide

private lemma pair_finset_eq_of_lt {a₁ b₁ a₂ b₂ : ℕ} (h1 : b₁ < a₁) (h2 : b₂ < a₂)
    (heq : ({a₁, b₁} : Finset ℕ) = {a₂, b₂}) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1m : a₁ ∈ ({a₂, b₂} : Finset ℕ) := by rw [← heq]; simp
  have h2m : b₁ ∈ ({a₂, b₂} : Finset ℕ) := by rw [← heq]; simp
  have h3m : a₂ ∈ ({a₁, b₁} : Finset ℕ) := by rw [heq]; simp
  have h4m : b₂ ∈ ({a₁, b₁} : Finset ℕ) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m h3m h4m
  omega

/-- Exact cardinality of `unorderedOddPrimePairs10e8`: there are `710` distinct unordered pairs
`{p, q}` covered by `p ^ 2 * q ^ 3 ≤ 10 ^ 8`. -/
theorem card_unorderedOddPrimePairs10e8 : unorderedOddPrimePairs10e8.card = 710 := by
  rw [← card_oddPrimePairs10e8_filter_gt]
  symm
  refine Finset.card_bij (fun x _ ↦ ({x.1, x.2} : Finset ℕ)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image_of_mem _ hx.1
  · intro x hx y hy heq
    rw [Finset.mem_filter] at hx hy
    have hxy := pair_finset_eq_of_lt hx.2 hy.2 heq
    exact Prod.ext hxy.1 hxy.2
  · intro S hS
    rw [unorderedOddPrimePairs10e8, Finset.mem_image] at hS
    rcases hS with ⟨⟨p, q⟩, hpq, rfl⟩
    have hmem := mem_oddPrimePairs10e8_iff.mp hpq
    rcases lt_or_gt_of_ne hmem.2.2.2.2.1 with hlt | hgt
    · have hswap_le : q ^ 2 * p ^ 3 ≤ 10 ^ 8 :=
        (lt_p2q3_swap hmem.1.pos hlt).le.trans hmem.2.2.2.2.2
      have hswap : (q, p) ∈ oddPrimePairs10e8 := mem_oddPrimePairs10e8_iff.mpr
        ⟨hmem.2.1, hmem.1, hmem.2.2.2.1, hmem.2.2.1, hmem.2.2.2.2.1.symm, hswap_le⟩
      exact ⟨(q, p), Finset.mem_filter.mpr ⟨hswap, hlt⟩, Finset.pair_comm q p⟩
    · exact ⟨(p, q), Finset.mem_filter.mpr ⟨hpq, hgt⟩, rfl⟩

/-! ### 3. Repaired Computational Verification (`prop:computation`) -/

/-- Repaired computational verification for `p ^ 2 * q ^ 3 ≤ 10 ^ 8`: for every pair `(p, q)`
of distinct odd primes with `p ^ 2 * q ^ 3 ≤ 10 ^ 8`, `dStar p q` is the unique integral circulant
energy maximizer, `E(p ^ 2 * q ^ 3, dStar p q) = closedFormEnergy p q`, and the Kronecker
eigenvalue formulas hold. Moreover, the full search domain comprises `891` ordered pairs (`891`
distinct orders `p ^ 2 * q ^ 3`, `710` unordered prime pairs `{p, q}`, `1,823,877` divisor-set
comparisons, largest prime `1913`). -/
theorem proposition_computation :
    oddPrimePairs10e8.card = 891 ∧
    oddPrimeOrders10e8.card = 891 ∧
    unorderedOddPrimePairs10e8.card = 710 ∧
    oddPrimePairs10e8.card * (2 ^ 11 - 1) = 1823877 ∧
    (∀ p q : ℕ, (hp : p.Prime) → (hq : q.Prime) → p ≠ 2 → q ≠ 2 → p ≠ q →
      p ^ 2 * q ^ 3 ≤ 10 ^ 8 →
      let _ : NeZero (p ^ 2 * q ^ 3) := ⟨p2q3_ne_zero hp hq⟩
      SimpleGraph.IsUniqueIcgEnergyMaximizer (p ^ 2 * q ^ 3) (dStar p q) ∧
        (SimpleGraph.icgGraph (p ^ 2 * q ^ 3) (dStar p q)).energy = (closedFormEnergy p q : ℝ) ∧
        ((∀ a ≤ 2, ∀ b ≤ 2,
          SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ a * q ^ b) =
            alphaFactor p a * altGeomSum q b) ∧
         SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 0 * q ^ 3) =
           (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2 ∧
         SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 1 * q ^ 3) =
           ((p : ℤ) - 1) * (2 - 2 * (q : ℤ) + 2 * (q : ℤ) ^ 2 - (q : ℤ) ^ 3) ∧
         SimpleGraph.icgGraphEigenvalue (p ^ 2 * q ^ 3) (dStar p q) (p ^ 2 * q ^ 3) =
           ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) +
             ((p : ℤ) - 1) * (q : ℤ) ^ 3)) := by
  refine ⟨card_oddPrimePairs10e8, card_oddPrimeOrders10e8, card_unorderedOddPrimePairs10e8,
    by rw [card_oddPrimePairs10e8]; norm_num, ?_⟩
  have hmem_all : ∀ x ∈ oddPrimePairs10e8,
      ∀ (hp : x.1.Prime) (hq : x.2.Prime),
      let _ : NeZero (x.1 ^ 2 * x.2 ^ 3) := ⟨p2q3_ne_zero hp hq⟩
      SimpleGraph.IsUniqueIcgEnergyMaximizer (x.1 ^ 2 * x.2 ^ 3) (dStar x.1 x.2) ∧
        (SimpleGraph.icgGraph (x.1 ^ 2 * x.2 ^ 3) (dStar x.1 x.2)).energy =
          (closedFormEnergy x.1 x.2 : ℝ) ∧
        ((∀ a ≤ 2, ∀ b ≤ 2,
          SimpleGraph.icgGraphEigenvalue (x.1 ^ 2 * x.2 ^ 3) (dStar x.1 x.2) (x.1 ^ a * x.2 ^ b) =
            alphaFactor x.1 a * altGeomSum x.2 b) ∧
         SimpleGraph.icgGraphEigenvalue (x.1 ^ 2 * x.2 ^ 3) (dStar x.1 x.2) (x.1 ^ 0 * x.2 ^ 3) =
           (x.2 : ℤ) ^ 3 - 2 * (x.2 : ℤ) ^ 2 + 2 * x.2 - 2 ∧
         SimpleGraph.icgGraphEigenvalue (x.1 ^ 2 * x.2 ^ 3) (dStar x.1 x.2) (x.1 ^ 1 * x.2 ^ 3) =
           ((x.1 : ℤ) - 1) * (2 - 2 * (x.2 : ℤ) + 2 * (x.2 : ℤ) ^ 2 - (x.2 : ℤ) ^ 3) ∧
         SimpleGraph.icgGraphEigenvalue (x.1 ^ 2 * x.2 ^ 3) (dStar x.1 x.2) (x.1 ^ 2 * x.2 ^ 3) =
           ((x.1 : ℤ) ^ 2 - 2 * x.1 + 2) * ((x.2 : ℤ) - 1) * ((x.2 : ℤ) ^ 2 + 1) +
             ((x.1 : ℤ) - 1) * (x.2 : ℤ) ^ 3) := by
    intro ⟨p, q⟩ hx hp hq
    obtain ⟨_, _, hp2, hq2, hpq, _⟩ := mem_oddPrimePairs10e8_iff.mp hx
    let _ : NeZero (p ^ 2 * q ^ 3) := ⟨p2q3_ne_zero hp hq⟩
    exact ⟨universality hp hq hp2 hq2 hpq, energy_icgGraph_dStar hp hq hpq,
      kronecker_factorisation hp hq hpq⟩
  intro p q hp hq hp2 hq2 hpq hle
  have hmem : (p, q) ∈ oddPrimePairs10e8 :=
    mem_oddPrimePairs10e8_iff.mpr ⟨hp, hq, hp2, hq2, hpq, hle⟩
  exact hmem_all (p, q) hmem hp hq

/-! ### 4. Table 2 / Proposition 1.4 Count-Erratum Witnesses and Discrepancies -/

/-- Ordered pairs in `oddPrimePairs10e8` with both primes `≤ 467`. -/
def oddPrimePairs10e8Le467 : Finset (ℕ × ℕ) :=
  oddPrimePairs10e8.filter fun x ↦ x.1 ≤ 467 ∧ x.2 ≤ 467

/-- Unordered pairs `{p, q}` covered when both primes are restricted to `≤ 467`. -/
def unorderedOddPrimePairs10e8Le467 : Finset (Finset ℕ) :=
  oddPrimePairs10e8Le467.image fun x ↦ ({x.1, x.2} : Finset ℕ)

private def expectedLe467Card (i : Fin 20) : ℕ :=
  match i.val with
  | 0 => 28 | 1 => 18 | 2 => 63 | 3 => 43 | 4 => 73 | 5 => 62 | 6 => 99 | 7 => 93 | 8 => 85
  | 9 => 54
  | _ => 0

private def expectedLe467GtCard (i : Fin 20) : ℕ :=
  match i.val with
  | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 7 | 4 => 35 | 5 => 61 | 6 => 99 | 7 => 93 | 8 => 85
  | 9 => 54
  | _ => 0

private lemma chunk_le467_card_eq (i : Fin 20) :
    ((oddPrimePairChunk i).filter fun x ↦ x.1 ≤ 467 ∧ x.2 ≤ 467).card =
      expectedLe467Card i := by
  fin_cases i <;> decide

private lemma chunk_le467_gt_card_eq (i : Fin 20) :
    ((oddPrimePairChunk i).filter fun x ↦ x.2 < x.1 ∧ x.1 ≤ 467 ∧ x.2 ≤ 467).card =
      expectedLe467GtCard i := by
  fin_cases i <;> decide

private lemma card_oddPrimePairs10e8Le467 : oddPrimePairs10e8Le467.card = 618 := by
  rw [oddPrimePairs10e8Le467, oddPrimePairs10e8, Finset.filter_biUnion,
    Finset.card_biUnion (fun i _ j _ hij ↦
      (oddPrimePairChunk_disjoint trivial trivial hij).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [chunk_le467_card_eq]
  decide

private lemma card_oddPrimePairs10e8Le467_gt :
    (oddPrimePairs10e8.filter fun x ↦ x.2 < x.1 ∧ x.1 ≤ 467 ∧ x.2 ≤ 467).card = 437 := by
  rw [oddPrimePairs10e8, Finset.filter_biUnion,
    Finset.card_biUnion (fun i _ j _ hij ↦
      (oddPrimePairChunk_disjoint trivial trivial hij).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [chunk_le467_gt_card_eq]
  decide

private lemma card_unorderedOddPrimePairs10e8Le467 :
    unorderedOddPrimePairs10e8Le467.card = 437 := by
  rw [← card_oddPrimePairs10e8Le467_gt]
  symm
  refine Finset.card_bij (fun x _ ↦ ({x.1, x.2} : Finset ℕ)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx.1, hx.2.2⟩)
  · intro x hx y hy heq
    rw [Finset.mem_filter] at hx hy
    have hxy := pair_finset_eq_of_lt hx.2.1 hy.2.1 heq
    exact Prod.ext hxy.1 hxy.2
  · intro S hS
    rw [unorderedOddPrimePairs10e8Le467, Finset.mem_image] at hS
    rcases hS with ⟨⟨p, q⟩, hpq, rfl⟩
    rw [oddPrimePairs10e8Le467, Finset.mem_filter] at hpq
    have hmem := mem_oddPrimePairs10e8_iff.mp hpq.1
    rcases lt_or_gt_of_ne hmem.2.2.2.2.1 with hlt | hgt
    · have hswap_le : q ^ 2 * p ^ 3 ≤ 10 ^ 8 :=
        (lt_p2q3_swap hmem.1.pos hlt).le.trans hmem.2.2.2.2.2
      have hswap : (q, p) ∈ oddPrimePairs10e8 := mem_oddPrimePairs10e8_iff.mpr
        ⟨hmem.2.1, hmem.1, hmem.2.2.2.1, hmem.2.2.1, hmem.2.2.2.2.1.symm, hswap_le⟩
      exact ⟨(q, p), Finset.mem_filter.mpr ⟨hswap, hlt, hpq.2.2, hpq.2.1⟩, Finset.pair_comm q p⟩
    · exact ⟨(p, q), Finset.mem_filter.mpr ⟨hpq.1, hgt, hpq.2⟩, rfl⟩

/-- Smallest omitted counterexample witness `(p, q) = (479, 3)` refuting the `p, q ≤ 467` prime
bound: `(479, 3)` consists of distinct odd primes with `479 ^ 2 * 3 ^ 3 = 6,194,907 ≤ 10 ^ 8`,
yet `467 < 479`. -/
theorem erratum_479_3_counterexample :
    Nat.Prime 479 ∧ Nat.Prime 3 ∧ (479 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 2 ∧ (479 : ℕ) ≠ 3 ∧
      479 ^ 2 * 3 ^ 3 ≤ 10 ^ 8 ∧ ¬ (479 ≤ 467) ∧
      (479, 3) ∈ oddPrimePairs10e8 ∧ (479, 3) ∉ oddPrimePairs10e8Le467 := by
  have hp : Nat.Prime 479 := (isPrimeLt1925_iff (by omega)).mp (by decide)
  have hq : Nat.Prime 3 := by decide
  have hmem : (479, 3) ∈ oddPrimePairs10e8 :=
    mem_oddPrimePairs10e8_iff.mpr ⟨hp, hq, by decide, by decide, by decide, by decide⟩
  refine ⟨hp, hq, by decide, by decide, by decide, by decide, by decide, hmem, ?_⟩
  simp only [oddPrimePairs10e8Le467, Finset.mem_filter]
  omega

/-- Largest prime counterexample witness `(p, q) = (1913, 3)`: consists of distinct odd primes
with `1913 ^ 2 * 3 ^ 3 = 98,808,363 ≤ 10 ^ 8`, refuting `467` as the largest prime appearing. -/
theorem erratum_1913_3_counterexample :
    Nat.Prime 1913 ∧ Nat.Prime 3 ∧ (1913 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 2 ∧ (1913 : ℕ) ≠ 3 ∧
      1913 ^ 2 * 3 ^ 3 ≤ 10 ^ 8 ∧ ¬ (1913 ≤ 467) ∧
      (1913, 3) ∈ oddPrimePairs10e8 ∧ (1913, 3) ∉ oddPrimePairs10e8Le467 := by
  have hp : Nat.Prime 1913 := (isPrimeLt1925_iff (by omega)).mp (by decide)
  have hq : Nat.Prime 3 := by decide
  have hmem : (1913, 3) ∈ oddPrimePairs10e8 :=
    mem_oddPrimePairs10e8_iff.mpr ⟨hp, hq, by decide, by decide, by decide, by decide⟩
  refine ⟨hp, hq, by decide, by decide, by decide, by decide, by decide, hmem, ?_⟩
  simp only [oddPrimePairs10e8Le467, Finset.mem_filter]
  omega

private lemma chunk_max_le_1913 (i : Fin 20) :
    ∀ x ∈ oddPrimePairChunk i, x.1 ≤ 1913 ∧ x.2 ≤ 1913 := by
  fin_cases i <;> decide

/-- `1913` is the exact maximum prime occurring across all pairs in `oddPrimePairs10e8`. -/
theorem erratum_1913_is_largest :
    (1913, 3) ∈ oddPrimePairs10e8 ∧
      ∀ x ∈ oddPrimePairs10e8, x.1 ≤ 1913 ∧ x.2 ≤ 1913 := by
  refine ⟨erratum_1913_3_counterexample.2.2.2.2.2.2.2.1, ?_⟩
  intro x hx
  rw [oddPrimePairs10e8, Finset.mem_biUnion] at hx
  rcases hx with ⟨i, _, hi⟩
  exact chunk_max_le_1913 i x hi

/-- Summary of the count discrepancies when restricting primes to `≤ 467` vs all `p^2 q^3 ≤ 10^8`:
restricting both primes to `≤ 467` produces `(618, 437)` (`1,265,046` comparisons), whereas the
complete range `p ^ 2 * q ^ 3 ≤ 10 ^ 8` contains `891` orders / ordered pairs, `710` unordered
pairs (`273` omitted), and `1,823,877` comparisons. -/
theorem erratum_count_discrepancy :
    oddPrimeOrders10e8.card = 891 ∧ oddPrimeOrders10e8.card ≠ 618 ∧
    unorderedOddPrimePairs10e8.card = 710 ∧ unorderedOddPrimePairs10e8.card ≠ 437 ∧
    oddPrimePairs10e8.card * 2047 = 1823877 ∧ oddPrimePairs10e8.card * 2047 ≠ 1265046 ∧
    oddPrimePairs10e8Le467.card = 618 ∧
    unorderedOddPrimePairs10e8Le467.card = 437 ∧
    oddPrimePairs10e8.card - oddPrimePairs10e8Le467.card = 273 := by
  rw [card_oddPrimeOrders10e8, card_unorderedOddPrimePairs10e8, card_oddPrimePairs10e8,
    card_oddPrimePairs10e8Le467, card_unorderedOddPrimePairs10e8Le467]
  decide

end Papers.arxiv_2604_09491
