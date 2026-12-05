module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a problem on
   partitions into distinct primes", arXiv:2610.19534, https://arxiv.org/abs/2610.19534, DOI:
   https://doi.org/10.1007/s40993-026-00795-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BoundedPrimeGaps.IsolatedPrimes
public import PaperLib.NumberTheory.Prime.Goldbach.Ternary
public import PaperLib.NumberTheory.Prime.Goldbach.Vinogradov
public import Papers.arxiv_2610_19534.Defs
public import Papers.arxiv_2610_19534.GapInequality
public import Papers.arxiv_2610_19534.ProductMinimal

import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Solution of Guy's Problem on Partitions into Distinct Primes

This module completes the formalization of John M. Campbell, *"On a problem on partitions into
distinct primes"*, `arXiv:2610.19534` (*Research in Number Theory*, 2026,
DOI: `10.1007/s40993-026-00795-2`):

* **Distinct-prime consequence of Vinogradov's theorem**: combining the ternary representation count
  `Goldbach.ternaryRepCount` and Vinogradov's asymptotic lower bound
  `Goldbach.vinogradov_ternaryRepCount_lower_bound` with the diagonal repeated-prime bound
  `≤ 3 * N` proves that every sufficiently large odd integer is the sum of three pairwise distinct
  primes (`exists_threshold_odd_sum_of_three_distinct_primes`,
  `exists_threshold_odd_primeFinset_card_three`).
* **Main theorem (`infinite_admitsDistinctPrimePartition_sub_ge`,
  `infinite_admitsDistinctPrimePartition_int_sub_ge`)**: for every positive integer `r`, there exist
  infinitely many positive integers `n` admitting partitions into distinct primes such that
  `L(n) - K(n) ≥ r`, solving the Riddell–Taylor–Guy problem (`quantifyGuy`) in the affirmative
  (`forall_pos_exists_maxPartCount_sub_maxProdPartCount_ge`,
  `forall_exists_maxPartCount_sub_maxProdPartCount_ge`).
* **Order-statistics sequences from the conclusion** (proved under standard Lean axioms): the
  1-indexed enumerating sequences `isolatedPrimeSeq` ($q_H(n)$), `appendProductMinimalSeq`
  ($q_A(n)$), `oddProductMinimalSumSeq` ($d_t(n)$), and `oddProductMinimalSetSeq` ($A_t(n)$), with
  existence, strict monotonicity, and initial-term evaluations $q_1(1) = 5$, $q_6(1) = 211$,
  $d_3(1) = 27$, and $A_3(1) = \{3, 5, 19\}$.

The distinct-prime Vinogradov lemma, the main unboundedness theorem, and all Section 3 sequence
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on the unconditional circle-method proof of
`Goldbach.vinogradov_ternaryRepCount_lower_bound`.

## Main declarations

* `Papers.arxiv_2610_19534.exists_vinogradov_ternaryRepCount_lower_bound`: Vinogradov's lower
  bound $R_3(N) \ge c N^2 / (\log N)^3$ for sufficiently large odd $N$.
* `Papers.arxiv_2610_19534.exists_threshold_odd_sum_of_three_distinct_primes`,
  `Papers.arxiv_2610_19534.exists_threshold_odd_primeFinset_card_three`: distinct-prime ternary
  Goldbach representations for sufficiently large odd integers.
* `Papers.arxiv_2610_19534.maxPartCount_sub_maxProdPartCount_ge_of_isolated`: deterministic
  part-count gap $L(n) - K(n) \ge r$ at $n = \sigma_x - d$.
* `Papers.arxiv_2610_19534.infinite_admitsDistinctPrimePartition_sub_ge`,
  `Papers.arxiv_2610_19534.infinite_admitsDistinctPrimePartition_int_sub_ge`: main theorem.
* `Papers.arxiv_2610_19534.forall_pos_exists_maxPartCount_sub_maxProdPartCount_ge`,
  `Papers.arxiv_2610_19534.forall_exists_maxPartCount_sub_maxProdPartCount_ge`: Guy's problem
  unboundedness proposition.
* `Papers.arxiv_2610_19534.isolatedPrimeSeq`,
  `Papers.arxiv_2610_19534.appendProductMinimalSeq`,
  `Papers.arxiv_2610_19534.oddProductMinimalSumSeq`,
  `Papers.arxiv_2610_19534.oddProductMinimalSetSeq`: enumerating sequences from Section 3.

## Source correspondence

* `PartitionPrimesV117.tex` (`arXiv:2610.19534`):
  * Equation `\label{quantifyGuy}` (lines 109–111):
    `forall_pos_exists_maxPartCount_sub_maxProdPartCount_ge`,
    `forall_exists_maxPartCount_sub_maxProdPartCount_ge`.
  * Equations `\label{defineR3N}`, `\label{displayVinogradov}` (lines 450–462):
    `Goldbach.ternaryRepCount`, `exists_vinogradov_ternaryRepCount_lower_bound`.
  * Lemma `\label{lemVinogradov}` (lines 464–486):
    `exists_threshold_odd_sum_of_three_distinct_primes`,
    `exists_threshold_odd_primeFinset_card_three`.
  * Equations `\label{Pnmminust}`, `\label{cardSngeq}` (lines 701–728):
    `maxPartCount_sub_maxProdPartCount_ge_of_isolated`.
  * Main Theorem (lines 675–746): `infinite_admitsDistinctPrimePartition_sub_ge`,
    `infinite_admitsDistinctPrimePartition_int_sub_ge`.
  * Section 3 sequences & `\label{infinitearray}` (lines 754–807): `isolatedPrimeSeq`,
    `appendProductMinimalSeq`, `oddProductMinimalSumSeq`, `oddProductMinimalSetSeq`,
    `isolatedPrimeSeq_one_one`, `isolatedPrimeSeq_six_one`, `oddProductMinimalSumSeq_three_one`,
    `oddProductMinimalSetSeq_three_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_19534

open PaperLib

/-! ### 1. Vinogradov's Three-Primes Lower Bound and Distinct-Prime Lemma -/

/-- Vinogradov's asymptotic lower bound for the ordered ternary prime representation count
`Goldbach.ternaryRepCount`: there exist constants `c > 0` and `N₀ > 0` such that every odd integer
`N ≥ N₀` satisfies `c * N ^ 2 / (log N) ^ 3 ≤ ternaryRepCount N`. -/
theorem exists_vinogradov_ternaryRepCount_lower_bound :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Odd N →
        c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (Goldbach.ternaryRepCount N : ℝ) := by
  obtain ⟨c, N₀, hc, hN₀, hvino⟩ := Goldbach.vinogradov_ternaryRepCount_lower_bound
  exact ⟨c, N₀, hc, Nat.lt_of_lt_of_le (by decide : 0 < 2) hN₀, hvino⟩

/-- Every sufficiently large odd natural number is the sum of three pairwise distinct primes,
proved by comparing Vinogradov's lower bound `c * N ^ 2 / (log N) ^ 3` against the `≤ 3 * N` bound
on ordered prime triples with a repeated entry. -/
theorem exists_threshold_odd_sum_of_three_distinct_primes :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = N := by
  obtain ⟨c, N₁, hc, _, hvino⟩ := Goldbach.vinogradov_ternaryRepCount_lower_bound
  obtain ⟨N₂, hgrowth⟩ :=
    Filter.eventually_atTop.mp (Goldbach.eventually_mul_lt_div_pow_log (K := 3) hc)
  refine ⟨max N₁ N₂, fun N hN hodd ↦ ?_⟩
  have hgt_real : (3 : ℝ) * (N : ℝ) < (Goldbach.ternaryRepCount N : ℝ) :=
    (hgrowth N ((le_max_right N₁ N₂).trans hN)).trans_le
      (hvino N ((le_max_left N₁ N₂).trans hN) hodd)
  have hgt : 3 * N < Goldbach.ternaryRepCount N := by exact_mod_cast hgt_real
  have hsum_le := Goldbach.ternaryRepCount_le_card_distinct_add_three_mul N
  have hpos : 0 < (Goldbach.distinctTernaryTriples N).card := by omega
  exact Goldbach.isSumOfThreeDistinctPrimes_iff.mp
    (Goldbach.distinctTernaryTriples_nonempty_iff.mp (Finset.card_pos.mp hpos))

/-- Finite-set form of the distinct-prime ternary Goldbach lemma: there exists a threshold `N₀`
such that every odd integer `N ≥ N₀` is the sum of a 3-element finite set of primes. -/
theorem exists_threshold_odd_primeFinset_card_three :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ C : Finset ℕ, IsPrimeFinset C ∧ C.card = 3 ∧ setSum C = N := by
  obtain ⟨N₀, h⟩ := exists_threshold_odd_sum_of_three_distinct_primes
  refine ⟨N₀, fun N hN hodd ↦ ?_⟩
  obtain ⟨C, hCp, hCcard, hCsum⟩ :=
    Goldbach.isSumOfThreeDistinctPrimes_iff_exists_finset.mp
      (Goldbach.isSumOfThreeDistinctPrimes_iff.mpr (h N hN hodd))
  exact ⟨C, isPrimeFinset_iff.mpr hCp, hCcard, by rwa [setSum_def]⟩

/-! ### 2. Main Theorem: Unboundedness of `L(n) - K(n)` -/

/-- Deterministic part-count difference bound at `n = primeSumLE x - d`: if `d` admits a
distinct-prime partition whose product-minimal prime set `A = minProdPrimeSet d` has cardinality
`r + 3`, `C` is a 3-element prime set summing to `d`, and `x > d` is a prime that is the unique
prime in `[x - 11 * setProd A, x + 11 * setProd A]`, then `n = primeSumLE x - d` is positive,
admits a distinct-prime partition, and satisfies `r ≤ maxPartCount n - maxProdPartCount n`. -/
theorem maxPartCount_sub_maxProdPartCount_ge_of_isolated {d r : ℕ}
    (hd : AdmitsDistinctPrimePartition d) (hcardA : (minProdPrimeSet d).card = r + 3)
    {C : Finset ℕ} (hCp : IsPrimeFinset C) (hCcard : C.card = 3) (hCsum : setSum C = d)
    {x : ℕ} (hx_gt : d < x) (hx_prime : x.Prime)
    (huniq : ∀ p ∈ Finset.Icc (x - 11 * setProd (minProdPrimeSet d))
      (x + 11 * setProd (minProdPrimeSet d)), p.Prime → p = x) :
    0 < primeSumLE x - d ∧
      AdmitsDistinctPrimePartition (primeSumLE x - d) ∧
      r ≤ maxPartCount (primeSumLE x - d) - maxProdPartCount (primeSumLE x - d) := by
  let A : Finset ℕ := minProdPrimeSet d
  let M : ℕ := setProd A
  let y : ℕ := Nat.nth Nat.Prime (Nat.primeCounting x)
  have hy_prime : y.Prime := prime_nth_primeCounting x
  have hxy : x < y := lt_nth_primeCounting x
  have hG : 11 * M < y - x := by
    by_contra! hle
    have hy_mem : y ∈ Finset.Icc (x - 11 * M) (x + 11 * M) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hyx : y = x := huniq y hy_mem hy_prime
    omega
  obtain ⟨hn_adm, -, hPn⟩ := admits_and_maxProdPrimeSet_eq_primesLE_sdiff hd hx_gt hx_prime hG
  let n : ℕ := primeSumLE x - d
  let m : ℕ := (Nat.primesLE x).card
  have hAp : IsPrimeFinset A := isPrimeFinset_minProdPrimeSet d
  have hAsum : setSum A = d := setSum_minProdPrimeSet hd
  have hAsub : A ⊆ Nat.primesLE x := subset_primesLE_of_setSum_lt hAp (hAsum.trans_lt hx_gt)
  have hx_mem_Bx : x ∈ Nat.primesLE x := Nat.mem_primesLE.mpr ⟨le_rfl, hx_prime⟩
  have hx_notMem_A : x ∉ A := fun hxA ↦ by
    have hle := le_setSum_of_mem hxA
    omega
  have hcard_Pn : maxProdPartCount n = m - (r + 3) := by
    rw [maxProdPartCount_def, hPn, Finset.card_sdiff_of_subset hAsub, hcardA]
  have ht_lt_m : r + 3 < m := by
    have hpos : 0 < (Nat.primesLE x \ A).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx_mem_Bx, hx_notMem_A⟩⟩
    rw [Finset.card_sdiff_of_subset hAsub, hcardA] at hpos
    omega
  have hCsub : C ⊆ Nat.primesLE x := subset_primesLE_of_setSum_lt hCp (hCsum.trans_lt hx_gt)
  have hBxC_prime : IsPrimeFinset (Nat.primesLE x \ C) := (isPrimeFinset_primesLE x).sdiff
  have hBxC_sum : setSum (Nat.primesLE x \ C) = n := by
    rw [setSum_sdiff hCsub, ← primeSumLE_def, hCsum]
  have hcard_Sn : m - 3 ≤ maxPartCount n := by
    have hle := card_le_maxPartCount hn_adm.pos hBxC_prime hBxC_sum
    rwa [Finset.card_sdiff_of_subset hCsub, hCcard] at hle
  refine ⟨hn_adm.pos, hn_adm, ?_⟩
  change r ≤ maxPartCount n - maxProdPartCount n
  omega

/-- **Main Theorem**: for every positive integer `r`, there exist infinitely many positive integers
`n` admitting partitions into distinct primes for which `L(n) - K(n) ≥ r`. -/
theorem infinite_admitsDistinctPrimePartition_sub_ge {r : ℕ} (hr : 0 < r) :
    {n : ℕ | 0 < n ∧ AdmitsDistinctPrimePartition n ∧
      r ≤ maxPartCount n - maxProdPartCount n}.Infinite := by
  let t : ℕ := r + 3
  have ht_gt_one : 1 < t := Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.add_le_add_right hr 3)
  obtain ⟨N₀, hVino⟩ := exists_threshold_odd_primeFinset_card_three
  obtain ⟨d, hd_gt, hd_odd, hd_adm, hcardA⟩ :=
    exists_odd_gt_card_minProdPrimeSet_eq ht_gt_one N₀
  obtain ⟨C, hCp, hCcard, hCsum⟩ := hVino d (Nat.le_of_lt hd_gt) hd_odd
  let A : Finset ℕ := minProdPrimeSet d
  let M : ℕ := setProd A
  have hM_pos : 0 < M := (isPrimeFinset_minProdPrimeSet d).setProd_pos
  have hH_pos : 0 < 11 * M := Nat.mul_pos (by decide) hM_pos
  let X : Set ℕ := {x : ℕ | d < x ∧ 11 * M < x ∧ x.Prime ∧
    ∀ p ∈ Finset.Icc (x - 11 * M) (x + 11 * M), p.Prime → p = x}
  have hX_inf : X.Infinite := infinite_primes_gt_unique_in_Icc hH_pos d
  have hinj : Set.InjOn (fun x : ℕ ↦ primeSumLE x - d) X := by
    have hstrict : StrictMonoOn (fun x : ℕ ↦ primeSumLE x - d) X := by
      intro x₁ hx₁ x₂ hx₂ hlt
      have hx₁_mem : x₁ ∈ Nat.primesLE x₁ := Nat.mem_primesLE.mpr ⟨le_rfl, hx₁.2.2.1⟩
      have hd_lt_sum₁ : d < primeSumLE x₁ := by
        rw [primeSumLE_def]
        exact lt_of_lt_of_le hx₁.1 (le_setSum_of_mem hx₁_mem)
      have hsum_lt : primeSumLE x₁ < primeSumLE x₂ :=
        primeSumLE_lt_primeSumLE_of_prime hlt hx₂.2.2.1
      dsimp only
      omega
    exact hstrict.injOn
  refine (hX_inf.image hinj).mono ?_
  rintro n ⟨x, hxX, rfl⟩
  exact maxPartCount_sub_maxProdPartCount_ge_of_isolated hd_adm hcardA hCp hCcard hCsum
    hxX.1 hxX.2.2.1 hxX.2.2.2

/-- Signed-integer formulation of the main theorem: for every positive integer `r`, there exist
infinitely many positive integers `n` admitting partitions into distinct primes such that
`(r : ℤ) ≤ (L(n) : ℤ) - (K(n) : ℤ)`. -/
theorem infinite_admitsDistinctPrimePartition_int_sub_ge {r : ℕ} (hr : 0 < r) :
    {n : ℕ | 0 < n ∧ AdmitsDistinctPrimePartition n ∧
      (r : ℤ) ≤ (maxPartCount n : ℤ) - (maxProdPartCount n : ℤ)}.Infinite := by
  refine (infinite_admitsDistinctPrimePartition_sub_ge hr).mono ?_
  rintro n ⟨hn_pos, hn_adm, hdiff⟩
  have hKL : maxProdPartCount n ≤ maxPartCount n := maxProdPartCount_le_maxPartCount n
  exact ⟨hn_pos, hn_adm, by omega⟩

/-- Affirmative solution of Guy's problem for positive `r`: for every positive integer `r`, there
exists a positive integer `n` admitting a partition into distinct primes with
`r ≤ L(n) - K(n)`. -/
theorem forall_pos_exists_maxPartCount_sub_maxProdPartCount_ge {r : ℕ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ AdmitsDistinctPrimePartition n ∧
      r ≤ maxPartCount n - maxProdPartCount n :=
  let ⟨n, hn⟩ := (infinite_admitsDistinctPrimePartition_sub_ge hr).nonempty
  ⟨n, hn⟩

/-- Affirmative solution of Guy's problem across all nonnegative integers `r`: for every `r : ℕ`,
there exists a positive integer `n` admitting a partition into distinct primes with
`(r : ℤ) ≤ (L(n) : ℤ) - (K(n) : ℤ)`. -/
theorem forall_exists_maxPartCount_sub_maxProdPartCount_ge (r : ℕ) :
    ∃ n : ℕ, 0 < n ∧ AdmitsDistinctPrimePartition n ∧
      (r : ℤ) ≤ (maxPartCount n : ℤ) - (maxProdPartCount n : ℤ) := by
  obtain ⟨n, hn_pos, hn_adm, hdiff⟩ :=
    (infinite_admitsDistinctPrimePartition_int_sub_ge (Nat.succ_pos r)).nonempty
  exact ⟨n, hn_pos, hn_adm, by omega⟩

/-! ### 3. Enumerating Sequences from the Conclusion (Standard Lean Axioms) -/

private theorem nth_zero_eq_of_least {P : ℕ → Prop} {b : ℕ} (hb : P b)
    (hmin : ∀ k < b, ¬ P k) : Nat.nth P 0 = b := by
  rw [Nat.nth_zero]
  refine le_antisymm (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hb) (le_csInf ⟨b, hb⟩ ?_)
  intro a ha
  by_contra! hlt
  exact hmin a hlt ha

/-- The `n`-th smallest (1-indexed) prime `q > H` that is the unique prime in `[q - H, q + H]`. -/
noncomputable def isolatedPrimeSeq (H n : ℕ) : ℕ :=
  Nat.nth (Nat.IsIsolatedPrime H) (n - 1)

/-- Definitional expansion of `isolatedPrimeSeq`. -/
theorem isolatedPrimeSeq_def (H n : ℕ) :
    isolatedPrimeSeq H n = Nat.nth (Nat.IsIsolatedPrime H) (n - 1) := by rfl

/-- For every `H` and `n`, `isolatedPrimeSeq H n` is an `H`-isolated prime. -/
theorem isIsolatedPrime_isolatedPrimeSeq (H n : ℕ) :
    Nat.IsIsolatedPrime H (isolatedPrimeSeq H n) :=
  Nat.nth_mem_of_infinite (Nat.infinite_isIsolatedPrime H) (n - 1)

/-- For fixed `H`, `isolatedPrimeSeq H` is strictly increasing on positive indices `n ≥ 1`. -/
theorem strictMonoOn_isolatedPrimeSeq (H : ℕ) :
    StrictMonoOn (isolatedPrimeSeq H) (Set.Ici 1) := by
  intro n₁ hn₁ n₂ hn₂ hlt
  rw [Set.mem_Ici] at hn₁ hn₂
  exact Nat.nth_strictMono (Nat.infinite_isIsolatedPrime H) (by omega)

/-- The smallest `1`-isolated prime is `5`. -/
theorem isolatedPrimeSeq_one_one : isolatedPrimeSeq 1 1 = 5 := by
  rw [isolatedPrimeSeq_def, Nat.sub_self]
  refine nth_zero_eq_of_least Nat.isIsolatedPrime_one_five (fun k hk h ↦ ?_)
  interval_cases k
  · exact absurd h.prime Nat.not_prime_zero
  · exact absurd h.prime Nat.not_prime_one
  · exact Nat.not_isIsolatedPrime_two (le_refl 1) h
  · exact Nat.not_isIsolatedPrime_one_three h
  · exact absurd h.prime (by decide)

/-- The smallest `6`-isolated prime is `211`. -/
theorem isolatedPrimeSeq_six_one : isolatedPrimeSeq 6 1 = 211 := by
  rw [isolatedPrimeSeq_def, Nat.sub_self]
  refine nth_zero_eq_of_least Nat.isIsolatedPrime_six_211 (fun k hk h ↦ ?_)
  have hmem := (mem_tableOnePrimes_iff (by omega : k ≤ 787)).mpr h
  rw [tableOnePrimes_def] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

/-- The `n`-th smallest (1-indexed) prime `q > setSum A` such that `A ∪ {q}` is product-minimal. -/
noncomputable def appendProductMinimalSeq (A : Finset ℕ) (n : ℕ) : ℕ :=
  Nat.nth (fun q ↦ setSum A < q ∧ q.Prime ∧ IsProductMinimal (A ∪ {q})) (n - 1)

/-- Definitional expansion of `appendProductMinimalSeq`. -/
theorem appendProductMinimalSeq_def (A : Finset ℕ) (n : ℕ) :
    appendProductMinimalSeq A n =
      Nat.nth (fun q ↦ setSum A < q ∧ q.Prime ∧ IsProductMinimal (A ∪ {q})) (n - 1) := by rfl

/-- Specification of `appendProductMinimalSeq` for every nonempty product-minimal prime set `A`. -/
theorem appendProductMinimalSeq_spec {A : Finset ℕ} (hA : IsProductMinimal A) (hne : A.Nonempty)
    (n : ℕ) :
    setSum A < appendProductMinimalSeq A n ∧
      (appendProductMinimalSeq A n).Prime ∧
      IsProductMinimal (A ∪ {appendProductMinimalSeq A n}) :=
  Nat.nth_mem_of_infinite (infinite_primes_gt_union_singleton_isProductMinimal hA hne) (n - 1)

/-- Strict monotonicity of `appendProductMinimalSeq A` on `n ≥ 1` for nonempty product-minimal
`A`. -/
theorem strictMonoOn_appendProductMinimalSeq {A : Finset ℕ} (hA : IsProductMinimal A)
    (hne : A.Nonempty) : StrictMonoOn (appendProductMinimalSeq A) (Set.Ici 1) := by
  intro n₁ hn₁ n₂ hn₂ hlt
  rw [Set.mem_Ici] at hn₁ hn₂
  exact Nat.nth_strictMono (infinite_primes_gt_union_singleton_isProductMinimal hA hne) (by omega)

/-- The `n`-th smallest (1-indexed) odd integer `d` admitting a distinct-prime partition whose
product-minimal prime set has cardinality `t`. -/
noncomputable def oddProductMinimalSumSeq (t n : ℕ) : ℕ :=
  Nat.nth (fun d ↦ Odd d ∧ AdmitsDistinctPrimePartition d ∧ (minProdPrimeSet d).card = t) (n - 1)

/-- The product-minimal prime set associated with `oddProductMinimalSumSeq t n`. -/
noncomputable def oddProductMinimalSetSeq (t n : ℕ) : Finset ℕ :=
  minProdPrimeSet (oddProductMinimalSumSeq t n)

/-- Definitional expansion of `oddProductMinimalSumSeq`. -/
theorem oddProductMinimalSumSeq_def (t n : ℕ) :
    oddProductMinimalSumSeq t n =
      Nat.nth (fun d ↦ Odd d ∧ AdmitsDistinctPrimePartition d ∧ (minProdPrimeSet d).card = t)
        (n - 1) := by rfl

/-- Definitional expansion of `oddProductMinimalSetSeq`. -/
theorem oddProductMinimalSetSeq_def (t n : ℕ) :
    oddProductMinimalSetSeq t n = minProdPrimeSet (oddProductMinimalSumSeq t n) := by rfl

/-- Specification of `oddProductMinimalSumSeq` and `oddProductMinimalSetSeq` for `t > 1`. -/
theorem oddProductMinimalSumSeq_spec {t : ℕ} (ht : 1 < t) (n : ℕ) :
    Odd (oddProductMinimalSumSeq t n) ∧
      AdmitsDistinctPrimePartition (oddProductMinimalSumSeq t n) ∧
      (oddProductMinimalSetSeq t n).card = t :=
  Nat.nth_mem_of_infinite (infinite_odd_card_minProdPrimeSet_eq ht) (n - 1)

/-- Strict monotonicity of `oddProductMinimalSumSeq t` on `n ≥ 1` for `t > 1`. -/
theorem strictMonoOn_oddProductMinimalSumSeq {t : ℕ} (ht : 1 < t) :
    StrictMonoOn (oddProductMinimalSumSeq t) (Set.Ici 1) := by
  intro n₁ hn₁ n₂ hn₂ hlt
  rw [Set.mem_Ici] at hn₁ hn₂
  exact Nat.nth_strictMono (infinite_odd_card_minProdPrimeSet_eq ht) (by omega)

/-- The smallest odd integer whose product-minimal prime set has cardinality `3` is `27`. -/
theorem oddProductMinimalSumSeq_three_one : oddProductMinimalSumSeq 3 1 = 27 := by
  rw [oddProductMinimalSumSeq_def, Nat.sub_self]
  obtain ⟨hodd, hadm, _, hcard, hleast⟩ := least_odd_card_minProdPrimeSet_eq_three
  exact nth_zero_eq_of_least ⟨hodd, hadm, hcard⟩ hleast

/-- The product-minimal prime set associated with `oddProductMinimalSumSeq 3 1` is `{3, 5, 19}`. -/
theorem oddProductMinimalSetSeq_three_one :
    oddProductMinimalSetSeq 3 1 = ({3, 5, 19} : Finset ℕ) := by
  rw [oddProductMinimalSetSeq_def, oddProductMinimalSumSeq_three_one]
  exact least_odd_card_minProdPrimeSet_eq_three.2.2.1

end Papers.arxiv_2610_19534
