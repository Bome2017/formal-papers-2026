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
public import Papers.arxiv_2610_19534.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Minimal Prime Sets and Prescribed Odd Cardinalities

This module formalizes the existence and construction of arbitrarily large product-minimal finite
sets of primes and odd integers whose unique product-minimal prime partition has prescribed
cardinality $t > 1$, together with explicit finite verifications of the associated prime-gap and
three-part product-minimal benchmarks, proved under standard Lean axioms.

## Main Results

* `Papers.arxiv_2610_19534.exists_prime_gt_unique_in_Icc` and
  `Papers.arxiv_2610_19534.infinite_primes_gt_unique_in_Icc`: Sierpiński's 1948 lemma on
  arbitrarily large and infinitely many primes $q > H$ that are the unique prime in
  $[q - H, q + H]$ for $H > 0$.
* `Papers.arxiv_2610_19534.tableOnePrimes`,
  `Papers.arxiv_2610_19534.mem_tableOnePrimes_isIsolatedPrime`, and
  `Papers.arxiv_2610_19534.mem_tableOnePrimes_iff`: exact characterization of the ten smallest
  $6$-isolated primes up to $787$.
* `Papers.arxiv_2610_19534.sq_le_two_pow_succ`: inductive inequality $\ell^2 \le 2^{\ell + 1}$
  for positive integers $\ell$.
* `Papers.arxiv_2610_19534.eq_insert_of_unique_prime_in_Icc`,
  `Papers.arxiv_2610_19534.insert_isProductMinimal_of_unique_prime_in_Icc`,
  `Papers.arxiv_2610_19534.exists_prime_gt_union_singleton_isProductMinimal`, and
  `Papers.arxiv_2610_19534.infinite_primes_gt_union_singleton_isProductMinimal`: preservation of
  product-minimality under adjoining a sufficiently isolated prime $q > 4 v(A)^2$, yielding
  arbitrarily large primes $q > s(A)$ for which $A \cup \{q\}$ is product-minimal.
* `Papers.arxiv_2610_19534.isProductMinimal_singleton_two`,
  `Papers.arxiv_2610_19534.isProductMinimal_singleton_three`,
  `Papers.arxiv_2610_19534.exists_odd_gt_card_minProdPrimeSet_eq`, and
  `Papers.arxiv_2610_19534.infinite_odd_card_minProdPrimeSet_eq`: existence of arbitrarily large
  odd integers $d$ whose product-minimal prime set has cardinality $t$ for every integer $t > 1$.
* `Papers.arxiv_2610_19534.isProductMinimal_three_five_nineteen`,
  `Papers.arxiv_2610_19534.tableTwoPrimes`,
  `Papers.arxiv_2610_19534.mem_tableTwoPrimes_props`,
  `Papers.arxiv_2610_19534.tableThreeEntries`,
  `Papers.arxiv_2610_19534.mem_tableThreeEntries_props`,
  `Papers.arxiv_2610_19534.odd_card_minProdPrimeSet_eq_three_iff_mem_tableThreeEntries`, and
  `Papers.arxiv_2610_19534.least_odd_card_minProdPrimeSet_eq_three`: verification that
  $\{3, 5, 19\}$ is product-minimal, verification that $\{3, 5, 19\} \cup \{q\}$ is
  product-minimal for all ten primes $q$ listed for $A = \{3, 5, 19\}$, and exact classification
  of the ten smallest odd integers $d \le 117$ whose product-minimal prime partition has size $3$,
  starting at $d = 27$.

## Source Correspondence

* `PartitionPrimesV117.tex` (`arXiv:2610.19534`), Section 2
  (lines 181–439):
  * Lemma 1 (`\label{qHlemma}`, lines 187–191): `exists_prime_gt_unique_in_Icc`,
    `infinite_primes_gt_unique_in_Icc` (also used at lines 691–694).
  * Example 1 & Table 1 (`\label{TableqH}`, lines 193–226): `tableOnePrimes`,
    `mem_tableOnePrimes_isIsolatedPrime`, `mem_tableOnePrimes_iff`.
  * Lemma 2 (`\label{lemlargeprimes}`, lines 228–339) & Eq. (11) (`\label{squareleqpower}`,
    lines 291–294): `sq_le_two_pow_succ`, `eq_insert_of_unique_prime_in_Icc`,
    `insert_isProductMinimal_of_unique_prime_in_Icc`,
    `exists_prime_gt_union_singleton_isProductMinimal`,
    `infinite_primes_gt_union_singleton_isProductMinimal`.
  * Example 2 & Table 2 (`\label{TableAq}`, lines 341–375):
    `isProductMinimal_three_five_nineteen`, `tableTwoPrimes`, `mem_tableTwoPrimes_props`.
  * Lemma 3 (`\label{lemmatd}`, lines 377–403): `isProductMinimal_singleton_two`,
    `isProductMinimal_singleton_three`, `exists_odd_gt_card_minProdPrimeSet_eq`,
    `infinite_odd_card_minProdPrimeSet_eq`.
  * Example 3 & Table 3 (`\label{extd}`, lines 405–439): `tableThreeEntries`,
    `mem_tableThreeEntries_props`,
    `odd_card_minProdPrimeSet_eq_three_iff_mem_tableThreeEntries`,
    `least_odd_card_minProdPrimeSet_eq_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_19534

/-! ### Bounded binary-tree range verifier -/

private def allBinRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allBinRange f d lo && allBinRange f d (lo + 2 ^ d)

private theorem allBinRange_eq_true_iff (f : ℕ → Bool) :
    ∀ (d lo : ℕ), allBinRange f d lo = true ↔ ∀ k < 2 ^ d, f (lo + k) = true
  | 0, lo => by simp [allBinRange]
  | d + 1, lo => by
    simp only [allBinRange, Bool.and_eq_true, allBinRange_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hlt : k < 2 ^ d
      · exact h1 k hlt
      · have h2' := h2 (k - 2 ^ d) (by rw [pow_succ] at hk; omega)
        rwa [show lo + 2 ^ d + (k - 2 ^ d) = lo + k by omega] at h2'
    · intro h
      refine ⟨fun k hk ↦ h k (by rw [pow_succ]; omega), fun k hk ↦ ?_⟩
      simpa [Nat.add_assoc] using h (2 ^ d + k) (by rw [pow_succ]; omega)

/-! ### Sierpiński's isolated-prime lemma and six-isolated prime benchmarks -/

/-- Sierpiński's theorem on isolated primes: for every positive integer `H` and threshold `B`,
there exists a prime `q > B` with `H < q` such that `q` is the unique prime in the closed
interval `Finset.Icc (q - H) (q + H)`. -/
theorem exists_prime_gt_unique_in_Icc {H : ℕ} (hH : 0 < H) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ H < q ∧ q.Prime ∧
      ∀ p ∈ Finset.Icc (q - H) (q + H), p.Prime → p = q := by
  obtain ⟨q, hgt, hq⟩ := Nat.exists_prime_gt_isIsolatedPrime H (B + H)
  obtain ⟨hHq, hqp, huniq⟩ := Nat.isIsolatedPrime_iff_Icc.mp hq
  exact ⟨q, lt_trans (Nat.lt_add_of_pos_right hH) hgt, hHq, hqp, huniq⟩

/-- For every positive integer `H` and lower bound `d`, there are infinitely many primes `q > d`
with `H < q` such that `q` is the unique prime in `Finset.Icc (q - H) (q + H)`. -/
theorem infinite_primes_gt_unique_in_Icc {H : ℕ} (hH : 0 < H) (d : ℕ) :
    {q : ℕ | d < q ∧ H < q ∧ q.Prime ∧
      ∀ p ∈ Finset.Icc (q - H) (q + H), p.Prime → p = q}.Infinite := by
  refine Nat.frequently_atTop_iff_infinite.mp (Filter.frequently_atTop'.mpr fun B ↦ ?_)
  obtain ⟨q, hgt, hHq, hqp, huniq⟩ := exists_prime_gt_unique_in_Icc hH (max B d)
  exact ⟨q, (le_max_left B d).trans_lt hgt, (le_max_right B d).trans_lt hgt, hHq, hqp, huniq⟩

/-- The ten smallest primes `q > 6` that are the unique prime in `[q - 6, q + 6]`. -/
def tableOnePrimes : List ℕ :=
  [211, 293, 409, 479, 631, 691, 701, 709, 719, 787]

/-- Explicit list expansion of `tableOnePrimes`. -/
theorem tableOnePrimes_def :
    tableOnePrimes = [211, 293, 409, 479, 631, 691, 701, 709, 719, 787] := by rfl

private def isPrimeLt1024Bool (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    allBinRange (fun d ↦ !(decide (2 ≤ d) && decide (d < p)) || decide (p % d ≠ 0)) 5 0

private theorem isPrimeLt1024Bool_eq_true_iff {p : ℕ} (hp1024 : p < 1024) :
    isPrimeLt1024Bool p = true ↔ p.Prime := by
  simp only [isPrimeLt1024Bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not, allBinRange_eq_true_iff,
    Nat.zero_add]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    obtain ⟨m, hm_dvd, hm2, hmp⟩ := Nat.exists_dvd_of_not_prime2 h2 hnp
    have hmk : m * (p / m) = p := Nat.mul_div_cancel' hm_dvd
    by_cases hm32 : m < 32
    · rcases hall m hm32 with hnot | hmod
      · exact hnot hm2 hmp
      · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
    · let k : ℕ := p / m
      have hmk' : m * k = p := hmk
      have hm_ge32 : 32 ≤ m := by omega
      have hk32 : k < 32 := by nlinarith
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k'
        · simp at hmk'
          omega
        · simp at hmk'
          omega
        · omega
      have hkp : k < p := by nlinarith
      have hk_dvd : k ∣ p := ⟨m, by rw [mul_comm]; exact hmk'.symm⟩
      rcases hall k (by simpa using hk32) with hnot | hmod
      · exact hnot hk2 hkp
      · exact hmod (Nat.mod_eq_zero_of_dvd hk_dvd)
  · intro hp
    refine ⟨hp.two_le, fun d _ ↦ ?_⟩
    by_cases hd : 2 ≤ d ∧ d < p
    · right
      intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
    · left
      exact fun h2 hlt ↦ hd ⟨h2, hlt⟩

private def isIsolatedSixBool (q : ℕ) : Bool :=
  decide (6 < q) && isPrimeLt1024Bool q &&
    allBinRange
      (fun p ↦ !(decide (p ≤ q + 6) && isPrimeLt1024Bool p) || decide (p = q)) 4 (q - 6)

private theorem isIsolatedSixBool_eq_true_iff {q : ℕ} (hq : q ≤ 787) :
    isIsolatedSixBool q = true ↔ Nat.IsIsolatedPrime 6 q := by
  have hq1024 : q < 1024 := by omega
  simp only [isIsolatedSixBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, not_and, decide_eq_true_eq, allBinRange_eq_true_iff,
    isPrimeLt1024Bool_eq_true_iff hq1024, Nat.isIsolatedPrime_iff]
  constructor
  · rintro ⟨⟨hgt, hqp⟩, hall⟩
    refine ⟨hgt, hqp, fun p hlo hhi hp ↦ ?_⟩
    have hp1024 : p < 1024 := by omega
    have hk : p - (q - 6) < 2 ^ 4 := by omega
    have hstep := hall (p - (q - 6)) hk
    rw [show q - 6 + (p - (q - 6)) = p by omega] at hstep
    rcases hstep with hnot | heq
    · exact absurd ((isPrimeLt1024Bool_eq_true_iff hp1024).mpr hp) (hnot hhi)
    · exact heq
  · rintro ⟨hgt, hqp, huniq⟩
    refine ⟨⟨hgt, hqp⟩, fun k hk ↦ ?_⟩
    have hp1024 : q - 6 + k < 1024 := by omega
    by_cases hhi : q - 6 + k ≤ q + 6
    · by_cases hp : (q - 6 + k).Prime
      · exact Or.inr (huniq (q - 6 + k) (by omega) hhi hp)
      · exact Or.inl (fun _ hpb ↦ hp ((isPrimeLt1024Bool_eq_true_iff hp1024).mp hpb))
    · exact Or.inl (fun h _ ↦ absurd h hhi)

private def checkTableOneAt (q : ℕ) : Bool :=
  !decide (q ≤ 787) ||
    (decide (q ∈ [211, 293, 409, 479, 631, 691, 701, 709, 719, 787]) == isIsolatedSixBool q)

private theorem checkTableOne_block0 : allBinRange checkTableOneAt 7 0 = true := by decide
private theorem checkTableOne_block1 : allBinRange checkTableOneAt 7 128 = true := by decide
private theorem checkTableOne_block2 : allBinRange checkTableOneAt 7 256 = true := by decide
private theorem checkTableOne_block3 : allBinRange checkTableOneAt 7 384 = true := by decide
private theorem checkTableOne_block4 : allBinRange checkTableOneAt 7 512 = true := by decide
private theorem checkTableOne_block5 : allBinRange checkTableOneAt 7 640 = true := by decide
private theorem checkTableOne_block6 : allBinRange checkTableOneAt 5 768 = true := by decide

private theorem checkTableOne_of_block {d lo q : ℕ}
    (h : allBinRange checkTableOneAt d lo = true) (hlo : lo ≤ q) (hhi : q < lo + 2 ^ d) :
    checkTableOneAt q = true := by
  have hstep := (allBinRange_eq_true_iff checkTableOneAt d lo).mp h (q - lo) (by omega)
  rwa [show lo + (q - lo) = q by omega] at hstep

/-- For every `q ≤ 787`, `q` belongs to `tableOnePrimes` if and only if `q` is `6`-isolated. -/
theorem mem_tableOnePrimes_iff {q : ℕ} (hq : q ≤ 787) :
    q ∈ tableOnePrimes ↔ Nat.IsIsolatedPrime 6 q := by
  have hcheck : checkTableOneAt q = true := by
    by_cases h0 : q < 128
    · exact checkTableOne_of_block checkTableOne_block0 (by omega) (by omega)
    · by_cases h1 : q < 256
      · exact checkTableOne_of_block checkTableOne_block1 (by omega) (by omega)
      · by_cases h2 : q < 384
        · exact checkTableOne_of_block checkTableOne_block2 (by omega) (by omega)
        · by_cases h3 : q < 512
          · exact checkTableOne_of_block checkTableOne_block3 (by omega) (by omega)
          · by_cases h4 : q < 640
            · exact checkTableOne_of_block checkTableOne_block4 (by omega) (by omega)
            · by_cases h5 : q < 768
              · exact checkTableOne_of_block checkTableOne_block5 (by omega) (by omega)
              · exact checkTableOne_of_block checkTableOne_block6 (by omega) (by omega)
  rw [tableOnePrimes_def, ← isIsolatedSixBool_eq_true_iff hq]
  simp only [checkTableOneAt, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq] at hcheck
  rcases hcheck with hnot | heq
  · exact absurd hq hnot
  · rw [← heq, decide_eq_true_eq]

/-- Every entry `q` of `tableOnePrimes` is a `6`-isolated prime. -/
theorem mem_tableOnePrimes_isIsolatedPrime {q : ℕ} (hq : q ∈ tableOnePrimes) :
    Nat.IsIsolatedPrime 6 q := by
  have hle : q ≤ 787 := by
    rw [tableOnePrimes_def] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  exact (mem_tableOnePrimes_iff hle).mp hq

/-! ### Adjoining isolated primes to product-minimal prime sets -/

/-- For every positive integer `ℓ`, `ℓ ^ 2 ≤ 2 ^ (ℓ + 1)`. -/
theorem sq_le_two_pow_succ {ℓ : ℕ} (hℓ : 0 < ℓ) : ℓ ^ 2 ≤ 2 ^ (ℓ + 1) := by
  refine Nat.le_induction (by norm_num) (fun k hk ih ↦ ?_) ℓ hℓ
  rcases eq_or_ne k 1 with rfl | hk1
  · norm_num
  · rcases eq_or_ne k 2 with rfl | hk2
    · norm_num
    · have hk3 : 3 ≤ k := by omega
      have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      nlinarith

private theorem card_le_two_mul_sqrt_setProd_erase {B : Finset ℕ} (hB : IsPrimeFinset B)
    {z : ℕ} (hz : z ∈ B) :
    (B.card : ℝ) ≤ 2 * Real.sqrt ((setProd (B.erase z) : ℕ) : ℝ) := by
  let R : ℕ := setProd (B.erase z)
  have hBne : B.Nonempty := ⟨z, hz⟩
  have hB_pos : 0 < B.card := Finset.card_pos.mpr hBne
  have hcard_erase : (B.erase z).card = B.card - 1 := Finset.card_erase_of_mem hz
  have h2pow_le_R : 2 ^ (B.card - 1) ≤ R :=
    hcard_erase ▸ pow_le_setProd_of_le (fun p hp ↦ (hB.erase z).two_le hp)
  have hsq_pow : B.card ^ 2 ≤ 2 ^ (B.card + 1) := sq_le_two_pow_succ hB_pos
  have hpow_split : 2 ^ (B.card + 1) = 4 * 2 ^ (B.card - 1) := by
    rw [show B.card + 1 = (B.card - 1) + 2 by omega, pow_add]
    ring
  have hsq_nat : B.card ^ 2 ≤ 4 * R := by omega
  have hsq_real : (B.card : ℝ) ^ 2 ≤ (2 * Real.sqrt (R : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg R)]
    exact_mod_cast hsq_nat
  nlinarith [Real.sqrt_nonneg (R : ℝ)]

private theorem exists_max_erase_lt_four_mul_sq {A : Finset ℕ} (hA_prime : IsPrimeFinset A)
    (hne : A.Nonempty) {q : ℕ} (hq_pos : 0 < q) {B : Finset ℕ} (hB : IsPrimeFinset B)
    (hsB : setSum B = setSum A + q) (hvB : setProd B ≤ q * setProd A) :
    ∃ z ∈ B, z.Prime ∧ IsPrimeFinset (B.erase z) ∧
      z + setSum (B.erase z) = setSum A + q ∧
      z * setProd (B.erase z) ≤ q * setProd A ∧
      setProd (B.erase z) < 4 * setProd A ^ 2 ∧
      setSum (B.erase z) ≤ setProd (B.erase z) := by
  let dA : ℕ := setSum A
  let M : ℕ := setProd A
  let H : ℕ := 4 * M ^ 2
  have hvA_ge2 : 2 ≤ M := hA_prime.two_le_setProd hne
  have hsA_pos : 0 < dA := hA_prime.setSum_pos hne
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with rfl | hneB
    · simp only [setSum_empty] at hsB
      omega
    · exact hneB
  let z : ℕ := B.max' hBne
  let B' : Finset ℕ := B.erase z
  let R : ℕ := setProd B'
  have hz_mem : z ∈ B := Finset.max'_mem B hBne
  have hz_prime : z.Prime := isPrimeFinset_iff.mp hB z hz_mem
  have hB'_prime : IsPrimeFinset B' := hB.erase z
  have hR_pos : 0 < R := hB'_prime.setProd_pos
  have hzu : z + setSum B' = dA + q := by
    rw [add_comm, ← hsB]
    exact setSum_erase_add hz_mem
  have hzR : z * R ≤ q * M := by
    rw [mul_comm]
    exact (setProd_erase_mul hz_mem).trans_le hvB
  have hdq_le : dA + q ≤ B.card * z := by
    rw [← hsB]
    exact setSum_le_card_mul_of_le (fun b hb ↦ Finset.le_max' B b hb)
  have hR_lt_card_mul : (R : ℝ) < (B.card : ℝ) * M := by
    have hz_pos_R : (0 : ℝ) < z := Nat.cast_pos.mpr hz_prime.pos
    have hsum_pos_R : (0 : ℝ) < (dA : ℝ) + q := by
      exact_mod_cast Nat.add_pos_left hsA_pos q
    have hstep1 : (R : ℝ) ≤ ((q : ℝ) * M) / z := by
      rw [le_div_iff₀ hz_pos_R, mul_comm]
      exact_mod_cast hzR
    have hstep2 : ((q : ℝ) * M) / z ≤ ((B.card : ℝ) * q * M) / ((dA : ℝ) + q) := by
      rw [div_le_div_iff₀ hz_pos_R hsum_pos_R]
      have hdq_R : (dA : ℝ) + q ≤ (B.card : ℝ) * z := by exact_mod_cast hdq_le
      have hqM_nonneg : (0 : ℝ) ≤ (q : ℝ) * M := by positivity
      nlinarith
    have hstep3 : ((B.card : ℝ) * q * M) / ((dA : ℝ) + q) < (B.card : ℝ) * M := by
      rw [div_lt_iff₀ hsum_pos_R]
      have hcard_pos_R : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
      have hvA_pos_R : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hBM_pos : (0 : ℝ) < (B.card : ℝ) * M := mul_pos hcard_pos_R hvA_pos_R
      have hsA_pos_R : (0 : ℝ) < dA := Nat.cast_pos.mpr hsA_pos
      have hmul_comm : (B.card : ℝ) * q * M = ((B.card : ℝ) * M) * q := by ring
      rw [hmul_comm]
      nlinarith
    exact lt_of_le_of_lt (hstep1.trans hstep2) hstep3
  have hcard_le_sqrt : (B.card : ℝ) ≤ 2 * Real.sqrt (R : ℝ) :=
    card_le_two_mul_sqrt_setProd_erase hB hz_mem
  have hR_lt_two_M_sqrt : (R : ℝ) < 2 * (M : ℝ) * Real.sqrt (R : ℝ) := by
    have hvA_pos_R : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hR_lt_H : R < H := by
    have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR_pos)
    have hR_sq : (R : ℝ) = Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg R)).symm
    have hsqrt_lt : Real.sqrt (R : ℝ) < 2 * (M : ℝ) := by nlinarith
    have hR_lt_H_real : (R : ℝ) < 4 * (M : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg R)]
      nlinarith [Real.sqrt_nonneg (R : ℝ)]
    have hcast : (R : ℝ) < (H : ℝ) := by
      dsimp [H]
      exact_mod_cast hR_lt_H_real
    exact_mod_cast hcast
  exact ⟨z, hz_mem, hz_prime, hB'_prime, hzu, hzR, hR_lt_H, hB'_prime.setSum_le_setProd⟩

/-- If `A` is a nonempty product-minimal finite set of primes and `q > 4 * setProd A ^ 2` is a
prime that is the unique prime in `[q - 4 * setProd A ^ 2, q + 4 * setProd A ^ 2]`, then any
finite set of primes `B` with `setSum B = setSum A + q` and `setProd B ≤ q * setProd A` equals
`insert q A`. -/
theorem eq_insert_of_unique_prime_in_Icc {A : Finset ℕ} (hA : IsProductMinimal A)
    (hne : A.Nonempty) {q : ℕ} (hq_prime : q.Prime) (hq_gt : 4 * setProd A ^ 2 < q)
    (huniq : ∀ p ∈ Finset.Icc (q - 4 * setProd A ^ 2) (q + 4 * setProd A ^ 2), p.Prime → p = q)
    {B : Finset ℕ} (hB : IsPrimeFinset B) (hsB : setSum B = setSum A + q)
    (hvB : setProd B ≤ q * setProd A) : B = insert q A := by
  let dA : ℕ := setSum A
  let M : ℕ := setProd A
  let H : ℕ := 4 * M ^ 2
  have hA_prime : IsPrimeFinset A := hA.isPrimeFinset
  have hvA_ge2 : 2 ≤ M := hA_prime.two_le_setProd hne
  have hsA_pos : 0 < dA := hA_prime.setSum_pos hne
  have hsA_le_vA : dA ≤ M := hA_prime.setSum_le_setProd
  have hvA_lt_H : M < H := by
    dsimp [H]
    nlinarith
  have hsA_lt_H : dA < H := lt_of_le_of_lt hsA_le_vA hvA_lt_H
  obtain ⟨z, hz_mem, hz_prime, _, hzu, hzR, hR_lt_H, hu_le_R⟩ :=
    exists_max_erase_lt_four_mul_sq hA_prime hne hq_prime.pos hB hsB hvB
  let u : ℕ := setSum (B.erase z)
  have hu_lt_H : u < H := lt_of_le_of_lt hu_le_R hR_lt_H
  have habs_eq : |(z : ℤ) - (q : ℤ)| = |(dA : ℤ) - (u : ℤ)| := by
    congr 1
    omega
  have habs_lt : |(z : ℤ) - (q : ℤ)| < (H : ℤ) := by
    rw [habs_eq, abs_lt]
    omega
  have hz_Icc : z ∈ Finset.Icc (q - H) (q + H) := by
    rw [Finset.mem_Icc]
    rw [abs_lt] at habs_lt
    have hHq : H < q := hq_gt
    omega
  have hzq : z = q := huniq z hz_Icc hz_prime
  have hq_mem_B : q ∈ B := hzq ▸ hz_mem
  have hs_erase : setSum (B.erase q) = setSum A := by
    have hzu' : q + setSum (B.erase q) = dA + q := by simpa [hzq] using hzu
    omega
  have hv_erase : setProd (B.erase q) ≤ setProd A := by
    have hzR' : q * setProd (B.erase q) ≤ q * M := by simpa [hzq] using hzR
    exact Nat.le_of_mul_le_mul_left hzR' hq_prime.pos
  have herase_eq : B.erase q = A := hA.eq_of_setProd_le (hB.erase q) hs_erase hv_erase
  rw [← Finset.insert_erase hq_mem_B, herase_eq]

/-- Adjoining a prime `q > 4 * setProd A ^ 2` that is the unique prime in
`[q - 4 * setProd A ^ 2, q + 4 * setProd A ^ 2]` to a nonempty product-minimal prime set `A`
produces a product-minimal prime set `insert q A`. -/
theorem insert_isProductMinimal_of_unique_prime_in_Icc {A : Finset ℕ} (hA : IsProductMinimal A)
    (hne : A.Nonempty) {q : ℕ} (hq_prime : q.Prime) (hq_gt : 4 * setProd A ^ 2 < q)
    (huniq : ∀ p ∈ Finset.Icc (q - 4 * setProd A ^ 2) (q + 4 * setProd A ^ 2), p.Prime → p = q) :
    IsProductMinimal (insert q A) := by
  have hvA_ge2 : 2 ≤ setProd A := hA.isPrimeFinset.two_le_setProd hne
  have hsA_le_vA : setSum A ≤ setProd A := hA.isPrimeFinset.setSum_le_setProd
  have hsA_lt_q : setSum A < q := by nlinarith
  have hq_notMem : q ∉ A := fun hqA ↦ (le_setSum_of_mem hqA).not_gt hsA_lt_q
  refine isProductMinimal_iff.mpr ⟨isPrimeFinset_insert.mpr ⟨hq_prime, hA.isPrimeFinset⟩, ?_⟩
  intro B hB hsB
  rw [setSum_insert hq_notMem, add_comm] at hsB
  rw [setProd_insert hq_notMem]
  rcases le_or_gt (setProd B) (q * setProd A) with hvB | hvB
  · have hBeq := eq_insert_of_unique_prime_in_Icc hA hne hq_prime hq_gt huniq hB hsB hvB
    rw [hBeq, setProd_insert hq_notMem]
  · exact hvB.le

/-- Given a nonempty product-minimal finite set of primes `A` and threshold `B`, there exists a
prime `q > B` with `setSum A < q` such that `A ∪ {q}` is product-minimal. -/
theorem exists_prime_gt_union_singleton_isProductMinimal {A : Finset ℕ}
    (hA : IsProductMinimal A) (hne : A.Nonempty) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ setSum A < q ∧ q.Prime ∧ IsProductMinimal (A ∪ {q}) := by
  have hvA_ge2 : 2 ≤ setProd A := hA.isPrimeFinset.two_le_setProd hne
  have hH_pos : 0 < 4 * setProd A ^ 2 := by positivity
  obtain ⟨q, hmax_lt, hH_lt, hq_prime, huniq⟩ :=
    exists_prime_gt_unique_in_Icc hH_pos (max B (setSum A))
  have hBq : B < q := (le_max_left B (setSum A)).trans_lt hmax_lt
  have hsAq : setSum A < q := (le_max_right B (setSum A)).trans_lt hmax_lt
  have hmin : IsProductMinimal (insert q A) :=
    insert_isProductMinimal_of_unique_prime_in_Icc hA hne hq_prime hH_lt huniq
  refine ⟨q, hBq, hsAq, hq_prime, ?_⟩
  rwa [Finset.union_comm A {q}, Finset.singleton_union]

/-- For every nonempty product-minimal finite set of primes `A`, there are infinitely many primes
`q > setSum A` such that `A ∪ {q}` is product-minimal. -/
theorem infinite_primes_gt_union_singleton_isProductMinimal {A : Finset ℕ}
    (hA : IsProductMinimal A) (hne : A.Nonempty) :
    {q : ℕ | setSum A < q ∧ q.Prime ∧ IsProductMinimal (A ∪ {q})}.Infinite := by
  refine Nat.frequently_atTop_iff_infinite.mp (Filter.frequently_atTop'.mpr fun B ↦ ?_)
  obtain ⟨q, hBq, hsAq, hqp, hmin⟩ :=
    exists_prime_gt_union_singleton_isProductMinimal hA hne B
  exact ⟨q, hBq, hsAq, hqp, hmin⟩

/-! ### Odd integers with product-minimal prime sets of prescribed size -/

/-- Every singleton finite set `{p}` of a prime `p` is product-minimal. -/
theorem isProductMinimal_singleton_of_prime {p : ℕ} (hp : p.Prime) :
    IsProductMinimal ({p} : Finset ℕ) := by
  refine isProductMinimal_iff.mpr ⟨isPrimeFinset_singleton.mpr hp, fun B hB hsB ↦ ?_⟩
  rw [setSum_singleton] at hsB
  rw [setProd_singleton, ← hsB]
  exact hB.setSum_le_setProd

/-- The singleton prime set `{2}` is product-minimal. -/
theorem isProductMinimal_singleton_two : IsProductMinimal ({2} : Finset ℕ) :=
  isProductMinimal_singleton_of_prime Nat.prime_two

/-- The singleton prime set `{3}` is product-minimal. -/
theorem isProductMinimal_singleton_three : IsProductMinimal ({3} : Finset ℕ) :=
  isProductMinimal_singleton_of_prime Nat.prime_three

private theorem step_union_singleton_isProductMinimal {A : Finset ℕ}
    (hA : IsProductMinimal A) (hne : A.Nonempty) (B : ℕ) :
    ∃ C : Finset ℕ, B < setSum C ∧ IsProductMinimal C ∧ C.Nonempty ∧
      C.card = A.card + 1 ∧ setSum C % 2 = (setSum A + 1) % 2 := by
  obtain ⟨q, hBq, hsAq, hqp, hmin⟩ :=
    exists_prime_gt_union_singleton_isProductMinimal hA hne B
  have hsA_ge2 : 2 ≤ setSum A := hA.isPrimeFinset.two_le_setSum hne
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
  have hq_notMem : q ∉ A := fun hqA ↦ (le_setSum_of_mem hqA).not_gt hsAq
  have hunion : A ∪ {q} = insert q A := by rw [Finset.union_comm, Finset.singleton_union]
  have hsum : setSum (A ∪ {q}) = setSum A + q := by
    rw [hunion, setSum_insert hq_notMem, add_comm]
  have hcard : (A ∪ {q}).card = A.card + 1 := by
    rw [hunion, Finset.card_insert_of_notMem hq_notMem]
  exact ⟨A ∪ {q}, by omega, hmin, hunion ▸ Finset.insert_nonempty q A, hcard, by omega⟩

private theorem iterate_union_singleton_isProductMinimal :
    ∀ (m : ℕ) {A : Finset ℕ}, IsProductMinimal A → A.Nonempty → (B : ℕ) → 1 ≤ m →
      ∃ C : Finset ℕ, B < setSum C ∧ IsProductMinimal C ∧ C.Nonempty ∧
        C.card = A.card + m ∧ setSum C % 2 = (setSum A + m) % 2
  | 0, _, _, _, _, hm => absurd hm (by norm_num)
  | 1, _, hA, hne, B, _ => step_union_singleton_isProductMinimal hA hne B
  | k + 2, _, hA, hne, B, _ => by
    obtain ⟨A₁, _, hmin₁, hne₁, hcard₁, hmod₁⟩ :=
      step_union_singleton_isProductMinimal hA hne 0
    obtain ⟨C, hBC, hCmin, hCne, hCcard, hCmod⟩ :=
      iterate_union_singleton_isProductMinimal (k + 1) hmin₁ hne₁ B (Nat.succ_pos k)
    exact ⟨C, hBC, hCmin, hCne, by omega, by omega⟩

/-- For every integer `t > 1` and threshold `B`, there exists an odd integer `d > B` admitting a
distinct-prime partition whose unique product-minimal prime set has cardinality `t`. -/
theorem exists_odd_gt_card_minProdPrimeSet_eq {t : ℕ} (ht : 1 < t) (B : ℕ) :
    ∃ d : ℕ, B < d ∧ Odd d ∧ AdmitsDistinctPrimePartition d ∧ (minProdPrimeSet d).card = t := by
  have hm : 1 ≤ t - 1 := Nat.le_sub_of_add_le ht
  rcases Nat.even_or_odd t with hEven | hOdd
  · obtain ⟨C, hBC, hCmin, hCne, hCcard, hCmod⟩ :=
      iterate_union_singleton_isProductMinimal (t - 1) isProductMinimal_singleton_two
        (Finset.singleton_nonempty 2) B hm
    have ht_mod : t % 2 = 0 := Nat.even_iff.mp hEven
    simp only [Finset.card_singleton, setSum_singleton] at hCcard hCmod
    have hodd_C : Odd (setSum C) := Nat.odd_iff.mpr (by omega)
    have hadm : AdmitsDistinctPrimePartition (setSum C) :=
      admitsDistinctPrimePartition_of_isPrimeFinset hCmin.isPrimeFinset hCne
    refine ⟨setSum C, hBC, hodd_C, hadm, ?_⟩
    rw [minProdPrimeSet_setSum_eq_self hCmin hCne]
    omega
  · obtain ⟨C, hBC, hCmin, hCne, hCcard, hCmod⟩ :=
      iterate_union_singleton_isProductMinimal (t - 1) isProductMinimal_singleton_three
        (Finset.singleton_nonempty 3) B hm
    have ht_mod : t % 2 = 1 := Nat.odd_iff.mp hOdd
    simp only [Finset.card_singleton, setSum_singleton] at hCcard hCmod
    have hodd_C : Odd (setSum C) := Nat.odd_iff.mpr (by omega)
    have hadm : AdmitsDistinctPrimePartition (setSum C) :=
      admitsDistinctPrimePartition_of_isPrimeFinset hCmin.isPrimeFinset hCne
    refine ⟨setSum C, hBC, hodd_C, hadm, ?_⟩
    rw [minProdPrimeSet_setSum_eq_self hCmin hCne]
    omega

/-- For every integer `t > 1`, there are infinitely many odd integers `d` admitting a
distinct-prime partition whose unique product-minimal prime set has cardinality `t`. -/
theorem infinite_odd_card_minProdPrimeSet_eq {t : ℕ} (ht : 1 < t) :
    {d : ℕ | Odd d ∧ AdmitsDistinctPrimePartition d ∧ (minProdPrimeSet d).card = t}.Infinite :=
  Nat.frequently_atTop_iff_infinite.mp
    (Filter.frequently_atTop'.mpr (exists_odd_gt_card_minProdPrimeSet_eq ht))

/-! ### Verified three-part product-minimal prime benchmarks up to `117` -/

private def primesDesc117 : List ℕ :=
  [113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53,
   47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

private theorem primesDesc117_complete_bin :
    allBinRange
      (fun p ↦ !(decide (p ≤ 117) && isPrimeLt1024Bool p) || decide (p ∈ primesDesc117))
      7 0 = true := by
  decide

private theorem mem_primesDesc117_of_prime_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 117) :
    p ∈ primesDesc117 := by
  have hp1024 : p < 1024 := by omega
  have hstep :=
    (allBinRange_eq_true_iff _ 7 0).mp primesDesc117_complete_bin p (by omega)
  simp only [Nat.zero_add, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, not_and, decide_eq_true_eq] at hstep
  rcases hstep with hnot | hmem
  · exact absurd ((isPrimeLt1024Bool_eq_true_iff hp1024).mpr hp) (hnot hle)
  · exact hmem

private theorem setSum_le_sum_of_subset_list :
    ∀ {ps : List ℕ} {B : Finset ℕ}, (∀ b ∈ B, b ∈ ps) → setSum B ≤ ps.sum
  | [], B, hsub => by
    have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      simpa using hsub b hb
    simp [hB]
  | p :: ps, B, hsub => by
    by_cases hp : p ∈ B
    · have herase : ∀ b ∈ B.erase p, b ∈ ps := by
        intro b hb
        rcases List.mem_cons.mp (hsub b (Finset.mem_of_mem_erase hb)) with rfl | hmem
        · exact absurd rfl (Finset.ne_of_mem_erase hb)
        · exact hmem
      have hle := setSum_le_sum_of_subset_list herase
      have hsum := setSum_erase_add hp
      simp only [List.sum_cons]
      omega
    · have hrest : ∀ b ∈ B, b ∈ ps := by
        intro b hb
        rcases List.mem_cons.mp (hsub b hb) with rfl | hmem
        · exact absurd hb hp
        · exact hmem
      have hle := setSum_le_sum_of_subset_list hrest
      simp only [List.sum_cons]
      omega

private def allSubsetsProdGe : List ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, bound, acc => decide (bound ≤ acc)
  | [], _ + 1, _, _ => true
  | p :: ps, t + 1, bound, acc =>
    if bound ≤ acc then true
    else if (p :: ps).sum < t + 1 then true
    else if t + 1 < p then allSubsetsProdGe ps (t + 1) bound acc
    else allSubsetsProdGe ps (t + 1 - p) bound (acc * p) &&
         allSubsetsProdGe ps (t + 1) bound acc

private theorem le_mul_setProd_of_allSubsetsProdGe :
    ∀ {ps : List ℕ} {target bound acc : ℕ},
      allSubsetsProdGe ps target bound acc = true →
      ∀ {B : Finset ℕ}, (∀ b ∈ B, b ∈ ps) → (∀ b ∈ B, 0 < b) →
        setSum B = target → bound ≤ acc * setProd B
  | _, 0, bound, acc, hok, B, _, hpos, hsum => by
    simp only [allSubsetsProdGe, decide_eq_true_eq] at hok
    have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      have hle := le_setSum_of_mem hb
      have hbpos := hpos b hb
      omega
    simp [hB, hok]
  | [], t + 1, _, _, _, B, hsub, _, hsum => by
    have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      simpa using hsub b hb
    simp [hB] at hsum
  | p :: ps, t + 1, bound, acc, hok, B, hsub, hpos, hsum => by
    simp only [allSubsetsProdGe] at hok
    split_ifs at hok with hacc hlsum hlt
    · exact le_trans hacc (Nat.le_mul_of_pos_right acc (setProd_pos hpos))
    · exfalso
      have hle := setSum_le_sum_of_subset_list hsub
      omega
    · have hp_notMem : p ∉ B := fun hpB ↦ by
        have hle := le_setSum_of_mem hpB
        omega
      have hrest : ∀ b ∈ B, b ∈ ps := by
        intro b hb
        rcases List.mem_cons.mp (hsub b hb) with rfl | hmem
        · exact absurd hb hp_notMem
        · exact hmem
      exact le_mul_setProd_of_allSubsetsProdGe hok hrest hpos hsum
    · obtain ⟨hok_with, hok_without⟩ := Bool.and_eq_true_iff.mp hok
      by_cases hpB : p ∈ B
      · have herase_sub : ∀ b ∈ B.erase p, b ∈ ps := by
          intro b hb
          rcases List.mem_cons.mp (hsub b (Finset.mem_of_mem_erase hb)) with rfl | hmem
          · exact absurd rfl (Finset.ne_of_mem_erase hb)
          · exact hmem
        have herase_pos : ∀ b ∈ B.erase p, 0 < b :=
          fun b hb ↦ hpos b (Finset.mem_of_mem_erase hb)
        have herase_sum : setSum (B.erase p) = t + 1 - p := by
          have hadd := setSum_erase_add hpB
          omega
        have hrec :=
          le_mul_setProd_of_allSubsetsProdGe hok_with herase_sub herase_pos herase_sum
        have hmul := setProd_erase_mul hpB
        calc
          bound ≤ acc * p * setProd (B.erase p) := hrec
          _ = acc * (setProd (B.erase p) * p) := by ring
          _ = acc * setProd B := by rw [hmul]
      · have hrest : ∀ b ∈ B, b ∈ ps := by
          intro b hb
          rcases List.mem_cons.mp (hsub b hb) with rfl | hmem
          · exact absurd hb hpB
          · exact hmem
        exact le_mul_setProd_of_allSubsetsProdGe hok_without hrest hpos hsum

private theorem isProductMinimal_of_allSubsetsProdGe {A : Finset ℕ} {d m : ℕ}
    (hA : IsPrimeFinset A) (hsA : setSum A = d) (hvA : setProd A = m) (hd : d ≤ 117)
    (hok : allSubsetsProdGe primesDesc117 d m 1 = true) :
    IsProductMinimal A := by
  refine isProductMinimal_iff.mpr ⟨hA, fun B hB hsB ↦ ?_⟩
  have hBp := isPrimeFinset_iff.mp hB
  have hsub : ∀ b ∈ B, b ∈ primesDesc117 := fun b hb ↦
    mem_primesDesc117_of_prime_le (hBp b hb) (by
      have hle := le_setSum_of_mem hb
      omega)
  have hpos : ∀ b ∈ B, 0 < b := fun b hb ↦ (hBp b hb).pos
  have hle := le_mul_setProd_of_allSubsetsProdGe hok hsub hpos (hsB.trans hsA)
  simpa [hvA] using hle

private theorem verify_three_prime_entry (p₁ p₂ p₃ d : ℕ)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hsum : p₁ + p₂ + p₃ = d) (hodd : Odd d) (hd : d ≤ 117)
    (hok : allSubsetsProdGe primesDesc117 d (p₁ * p₂ * p₃) 1 = true) :
    Odd d ∧ AdmitsDistinctPrimePartition d ∧ IsProductMinimal ({p₁, p₂, p₃} : Finset ℕ) ∧
      minProdPrimeSet d = ({p₁, p₂, p₃} : Finset ℕ) ∧ ({p₁, p₂, p₃} : Finset ℕ).card = 3 := by
  let A : Finset ℕ := {p₁, p₂, p₃}
  have hp₁_not : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by simp [h₁₂, h₁₃]
  have hp₂_not : p₂ ∉ ({p₃} : Finset ℕ) := by simp [h₂₃]
  have hA_prime : IsPrimeFinset A := by
    simp [A, hp₁, hp₂, hp₃]
  have hA_sum : setSum A = d := by
    rw [show A = insert p₁ (insert p₂ {p₃}) from rfl, setSum_insert hp₁_not,
      setSum_insert hp₂_not, setSum_singleton]
    omega
  have hA_prod : setProd A = p₁ * p₂ * p₃ := by
    rw [show A = insert p₁ (insert p₂ {p₃}) from rfl, setProd_insert hp₁_not,
      setProd_insert hp₂_not, setProd_singleton]
    ring
  have hA_card : A.card = 3 := by
    rw [show A = insert p₁ (insert p₂ {p₃}) from rfl, Finset.card_insert_of_notMem hp₁_not,
      Finset.card_insert_of_notMem hp₂_not, Finset.card_singleton]
  have hA_ne : A.Nonempty := Finset.insert_nonempty p₁ {p₂, p₃}
  have hA_min : IsProductMinimal A :=
    isProductMinimal_of_allSubsetsProdGe hA_prime hA_sum hA_prod hd hok
  have hadm : AdmitsDistinctPrimePartition d :=
    hA_sum ▸ admitsDistinctPrimePartition_of_isPrimeFinset hA_prime hA_ne
  have hmin_eq : minProdPrimeSet d = A :=
    hA_sum ▸ minProdPrimeSet_setSum_eq_self hA_min hA_ne
  exact ⟨hodd, hadm, hA_min, hmin_eq, hA_card⟩

/-- The finite prime set `{3, 5, 19}` is product-minimal. -/
theorem isProductMinimal_three_five_nineteen : IsProductMinimal ({3, 5, 19} : Finset ℕ) :=
  (verify_three_prime_entry 3 5 19 27 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)).2.2.1

/-! ### Verified extensions `{3, 5, 19} ∪ {q}` for the ten primes in Table 2 -/

/-- The ten primes `q > 27` listed in the benchmark table for `A = {3, 5, 19}` such that
`{3, 5, 19} ∪ {q}` is product-minimal. -/
def tableTwoPrimes : List ℕ :=
  [3323497, 6200989, 6579137, 7686541, 8310097, 8707537, 9675451, 10631471, 10861867, 10894189]

/-- Explicit list expansion of `tableTwoPrimes`. -/
theorem tableTwoPrimes_def :
    tableTwoPrimes =
      [3323497, 6200989, 6579137, 7686541, 8310097,
       8707537, 9675451, 10631471, 10861867, 10894189] := by rfl

private def primesAsc283 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283]

private def primeLe285Check (p : ℕ) : Bool :=
  !(decide (p ≤ 285) && isPrimeLt1024Bool p) || decide (p ∈ primesAsc283)

private theorem primesAsc283_bin0 : allBinRange primeLe285Check 7 0 = true := by decide
private theorem primesAsc283_bin1 : allBinRange primeLe285Check 7 128 = true := by decide
private theorem primesAsc283_bin2 : allBinRange primeLe285Check 5 256 = true := by decide

private theorem mem_primesAsc283_of_prime_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 285) :
    p ∈ primesAsc283 := by
  have hok : primeLe285Check p = true := by
    by_cases h1 : p < 128
    · simpa using (allBinRange_eq_true_iff primeLe285Check 7 0).mp primesAsc283_bin0 p (by omega)
    · by_cases h2 : p < 256
      · have h := (allBinRange_eq_true_iff primeLe285Check 7 128).mp primesAsc283_bin1
          (p - 128) (by omega)
        rwa [show 128 + (p - 128) = p by omega] at h
      · have h := (allBinRange_eq_true_iff primeLe285Check 5 256).mp primesAsc283_bin2
          (p - 256) (by omega)
        rwa [show 256 + (p - 256) = p by omega] at h
  simp only [primeLe285Check, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, not_and, decide_eq_true_eq] at hok
  rcases hok with hnot | hmem
  · exact absurd ((isPrimeLt1024Bool_eq_true_iff (by omega)).mpr hp) (hnot hle)
  · exact hmem

private def oddSumsProdLe285 : List ℕ :=
  [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 31, 33, 37, 39, 41, 43, 45, 47, 49,
   53, 55, 59, 61, 63, 67, 69, 71, 73, 75, 79, 81, 83, 85, 89, 91, 97, 99, 101, 103, 105,
   107, 109, 111, 113, 115, 127, 129, 131, 133, 137, 139, 141, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283]

private def allSubsetsProdLeOddSumMem : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], _, accSum, allowed =>
    decide (accSum % 2 = 0) || decide (accSum = 27) || decide (accSum ∈ allowed)
  | p :: ps, rem, accSum, allowed =>
    if rem < p then
      allSubsetsProdLeOddSumMem ps rem accSum allowed
    else
      allSubsetsProdLeOddSumMem ps (rem / p) (accSum + p) allowed &&
        allSubsetsProdLeOddSumMem ps rem accSum allowed

private theorem sum_dichotomy_of_allSubsetsProdLeOddSumMem :
    ∀ {ps : List ℕ} {rem accSum : ℕ} {allowed : List ℕ},
      allSubsetsProdLeOddSumMem ps rem accSum allowed = true →
      ∀ {B : Finset ℕ}, (∀ b ∈ B, b ∈ ps) → (∀ b ∈ B, 0 < b) →
        setProd B ≤ rem →
        (accSum + setSum B) % 2 = 0 ∨ accSum + setSum B = 27 ∨ accSum + setSum B ∈ allowed
  | [], _, accSum, allowed, hok, B, hsub, _, _ => by
    have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      simpa using hsub b hb
    simp only [allSubsetsProdLeOddSumMem, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hok
    simpa [hB] using hok
  | p :: ps, rem, accSum, allowed, hok, B, hsub, hpos, hprod => by
    simp only [allSubsetsProdLeOddSumMem] at hok
    split_ifs at hok with hlt
    · have hp_notMem : p ∉ B := fun hpB ↦ by
        have hmul := setProd_erase_mul hpB
        have herase_pos : 0 < setProd (B.erase p) :=
          setProd_pos fun b hb ↦ hpos b (Finset.mem_of_mem_erase hb)
        have hle : p ≤ setProd B := by
          calc
            p = 1 * p := (one_mul p).symm
            _ ≤ setProd (B.erase p) * p := Nat.mul_le_mul_right p herase_pos
            _ = setProd B := hmul
        omega
      have hrest : ∀ b ∈ B, b ∈ ps := by
        intro b hb
        rcases List.mem_cons.mp (hsub b hb) with rfl | hmem
        · exact absurd hb hp_notMem
        · exact hmem
      exact sum_dichotomy_of_allSubsetsProdLeOddSumMem hok hrest hpos hprod
    · simp only [Bool.and_eq_true] at hok
      by_cases hpB : p ∈ B
      · have herase_sub : ∀ b ∈ B.erase p, b ∈ ps := by
          intro b hb
          rcases List.mem_cons.mp (hsub b (Finset.mem_of_mem_erase hb)) with rfl | hmem
          · exact absurd rfl (Finset.ne_of_mem_erase hb)
          · exact hmem
        have herase_pos : ∀ b ∈ B.erase p, 0 < b :=
          fun b hb ↦ hpos b (Finset.mem_of_mem_erase hb)
        have hp_pos : 0 < p := hpos p hpB
        have herase_prod : setProd (B.erase p) ≤ rem / p := by
          rw [Nat.le_div_iff_mul_le hp_pos]
          exact (setProd_erase_mul hpB).trans_le hprod
        have hih := sum_dichotomy_of_allSubsetsProdLeOddSumMem hok.1 herase_sub herase_pos
          herase_prod
        have hsum_eq : accSum + p + setSum (B.erase p) = accSum + setSum B := by
          have h := setSum_erase_add hpB
          omega
        rwa [hsum_eq] at hih
      · have hrest : ∀ b ∈ B, b ∈ ps := by
          intro b hb
          rcases List.mem_cons.mp (hsub b hb) with rfl | hmem
          · exact absurd hb hpB
          · exact hmem
        exact sum_dichotomy_of_allSubsetsProdLeOddSumMem hok.2 hrest hpos hprod

private theorem oddSumsProdLe285_complete :
    allSubsetsProdLeOddSumMem primesAsc283 285 0 oddSumsProdLe285 = true := by decide

private def checkOddShiftDivisors (q : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | u :: us, d :: ds =>
    decide (1 < d ∧ d < q + 27 - u ∧ (q + 27 - u) % d = 0) &&
      checkOddShiftDivisors q us ds

private theorem not_prime_shift_of_checkOddShiftDivisors {q : ℕ} :
    ∀ {us ds : List ℕ}, checkOddShiftDivisors q us ds = true →
      ∀ {u : ℕ}, u ∈ us → ¬ (q + 27 - u).Prime
  | [], _, _, _, hu => nomatch hu
  | _ :: _, [], h, _, _ => nomatch h
  | u₀ :: us, d :: ds, h, u, hu => by
    simp only [checkOddShiftDivisors, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hu with rfl | hmem
    · obtain ⟨⟨hd1, hdlp, hdmod⟩, _⟩ := h
      intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with rfl | rfl <;> omega
    · exact not_prime_shift_of_checkOddShiftDivisors h.2 hmem

private theorem verify_tableTwo_prime (q : ℕ) (ws : List ℕ) (hq_prime : q.Prime)
    (hq_ge : 3323497 ≤ q)
    (hcomp : checkOddShiftDivisors q oddSumsProdLe285 ws = true) :
    27 < q ∧ q.Prime ∧ IsProductMinimal (({3, 5, 19} : Finset ℕ) ∪ {q}) := by
  let A : Finset ℕ := {3, 5, 19}
  have hA_min : IsProductMinimal A := isProductMinimal_three_five_nineteen
  have hA_prime : IsPrimeFinset A := hA_min.isPrimeFinset
  have hA_ne : A.Nonempty := Finset.insert_nonempty 3 {5, 19}
  have hA_sum : setSum A = 27 := by
    rw [setSum_insert (by decide), setSum_insert (by decide), setSum_singleton]
    norm_num
  have hA_prod : setProd A = 285 := by
    rw [setProd_insert (by decide), setProd_insert (by decide), setProd_singleton]
    norm_num
  have hq_notMem : q ∉ A := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hunion : A ∪ {q} = insert q A := by rw [Finset.union_comm, Finset.singleton_union]
  refine ⟨by omega, hq_prime, ?_⟩
  rw [hunion]
  refine isProductMinimal_iff.mpr ⟨isPrimeFinset_insert.mpr ⟨hq_prime, hA_prime⟩, ?_⟩
  intro B hB hsB
  rw [setSum_insert hq_notMem, hA_sum, add_comm] at hsB
  rw [setProd_insert hq_notMem, hA_prod]
  rcases le_or_gt (setProd B) (q * 285) with hvB | hvB
  · have hsB' : setSum B = setSum A + q := by omega
    have hvB' : setProd B ≤ q * setProd A := by simpa [hA_prod] using hvB
    obtain ⟨z, hz_mem, hz_prime, hB'_prime, hzu, hzR, hR_lt_H, hu_le_R⟩ :=
      exists_max_erase_lt_four_mul_sq hA_prime hA_ne hq_prime.pos hB hsB' hvB'
    rw [hA_sum] at hzu
    rw [hA_prod] at hzR hR_lt_H
    set B' : Finset ℕ := B.erase z
    set R : ℕ := setProd B'
    set u : ℕ := setSum B'
    have hR_le_285 : R ≤ 285 := by
      by_contra! hR_gt
      have hR_hi : R ≤ 324899 := by omega
      have hz_eq : z = q + 27 - u := by omega
      have hquad_nat : (q + 27 - R) * R ≤ q * 285 := by
        calc
          (q + 27 - R) * R ≤ (q + 27 - u) * R :=
            Nat.mul_le_mul_right R (by omega)
          _ = z * R := by rw [hz_eq]
          _ ≤ q * 285 := hzR
      have hquad_int : ((q : ℤ) + 27 - (R : ℤ)) * (R : ℤ) ≤ (q : ℤ) * 285 := by
        have hsub : ((q + 27 - R : ℕ) : ℤ) = (q : ℤ) + 27 - (R : ℤ) := by omega
        have hcast : (((q + 27 - R) * R : ℕ) : ℤ) ≤ ((q * 285 : ℕ) : ℤ) := by
          exact_mod_cast hquad_nat
        simpa [Nat.cast_mul, hsub] using hcast
      have hconc : (0 : ℤ) ≤ ((R : ℤ) - 286) * (324899 - (R : ℤ)) :=
        mul_nonneg (by omega) (by omega)
      have hq_int : (3323497 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_ge
      nlinarith
    have hB'_sub : ∀ b ∈ B', b ∈ primesAsc283 := by
      intro b hb
      have hbp : b.Prime := isPrimeFinset_iff.mp hB'_prime b hb
      have hb_le : b ≤ R := by
        have hmul := setProd_erase_mul hb
        have hpos : 0 < setProd (B'.erase b) := (hB'_prime.erase b).setProd_pos
        calc
          b = 1 * b := (one_mul b).symm
          _ ≤ setProd (B'.erase b) * b := Nat.mul_le_mul_right b hpos
          _ = R := hmul
      exact mem_primesAsc283_of_prime_le hbp (hb_le.trans hR_le_285)
    have hB'_pos : ∀ b ∈ B', 0 < b :=
      fun b hb ↦ (isPrimeFinset_iff.mp hB'_prime b hb).pos
    have hdich := sum_dichotomy_of_allSubsetsProdLeOddSumMem oddSumsProdLe285_complete
      hB'_sub hB'_pos hR_le_285
    rw [zero_add] at hdich
    change u % 2 = 0 ∨ u = 27 ∨ u ∈ oddSumsProdLe285 at hdich
    rcases hdich with hu_even | hu_27 | hu_odd
    · exfalso
      have hq_mod : q % 2 = 1 := Nat.odd_iff.mp (hq_prime.odd_of_ne_two (by omega))
      have hu_le : u ≤ 285 := hu_le_R.trans hR_le_285
      have hz_even : z % 2 = 0 := by omega
      have hz_gt2 : 2 < z := by omega
      rcases hz_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hz_even) with h | h <;>
        omega
    · have hzq : z = q := by omega
      have hq_mem_B : q ∈ B := hzq ▸ hz_mem
      have hs_erase : setSum (B.erase q) = setSum A := by
        rw [hA_sum, ← hzq]
        exact hu_27
      have hv_erase : setProd (B.erase q) ≤ setProd A := by
        rw [hA_prod, ← hzq]
        exact hR_le_285
      have herase_eq : B.erase q = A := hA_min.eq_of_setProd_le (hB.erase q) hs_erase hv_erase
      have hBeq : B = insert q A := by rw [← Finset.insert_erase hq_mem_B, herase_eq]
      rw [hBeq, setProd_insert hq_notMem, hA_prod]
    · exfalso
      have hu_le : u ≤ 285 := hu_le_R.trans hR_le_285
      have hz_eq : z = q + 27 - u := by omega
      exact not_prime_shift_of_checkOddShiftDivisors hcomp hu_odd (hz_eq ▸ hz_prime)
  · exact hvB.le

/-- Every prime `q` in `tableTwoPrimes` satisfies `27 < q`, `q.Prime`, and
`IsProductMinimal ({3, 5, 19} ∪ {q})`. -/
theorem mem_tableTwoPrimes_props {q : ℕ} (hq : q ∈ tableTwoPrimes) :
    27 < q ∧ q.Prime ∧ IsProductMinimal (({3, 5, 19} : Finset ℕ) ∪ {q}) := by
  rw [tableTwoPrimes_def] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verify_tableTwo_prime 3323497
      [1069, 109, 3, 5, 43, 3, 7, 11, 3, 173, 41, 3, 5, 3, 251, 3, 5, 17, 3, 31, 23, 3, 53, 3,
       5, 3, 19, 3, 5, 7, 3, 17, 3, 113, 11, 3, 5, 3, 3, 5, 19, 3, 11, 31, 3, 863, 7, 3, 3, 5,
       677, 3, 281, 3, 7, 5, 3, 3, 3, 1597, 139, 5, 3, 13, 3, 7, 3, 3, 3, 71, 3, 383, 5, 3,
       271, 67, 509, 5, 3, 3, 7, 3]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 6200989
      [7, 19, 3, 23, 5, 3, 593, 7, 3, 5, 433, 3, 13, 3, 29, 3, 1303, 5, 3, 7, 197, 3, 41, 3, 7,
       3, 11, 3, 53, 5, 3, 37, 3, 5, 149, 3, 71, 3, 3, 67, 5, 3, 461, 11, 3, 5, 17, 3, 3, 7, 5,
       3, 181, 3, 5, 29, 3, 3, 3, 409, 11, 31, 3, 5, 3, 379, 3, 3, 3, 7, 3, 19, 11, 3, 5, 293,
       13, 7, 3, 3, 5, 3]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 6579137
      [31, 3, 13, 5, 3, 137, 19, 3, 5, 29, 3, 7, 3, 11, 13, 23, 5, 3, 919, 17, 3, 5, 3, 107, 3,
       1637, 541, 7, 5, 3, 1163, 11, 5, 7, 3, 13, 3, 19, 11, 5, 3, 379, 241, 3, 5, 13, 3, 53,
       31, 5, 3, 59, 3, 5, 11, 3, 7, 37, 11, 3, 3, 3, 17, 3, 7, 3, 5, 239, 229, 3, 5, 3, 3, 13,
       3, 3, 3, 3, 1993, 7, 3, 17]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 7686541
      [5, 157, 3, 107, 41, 3, 7, 43, 3, 11, 5, 3, 7, 3, 5, 3, 2521, 181, 3, 13, 47, 3, 5, 3,
       167, 3, 5, 3, 17, 7, 3, 443, 3, 2239, 5, 3, 29, 3, 3, 7, 1307, 3, 79, 59, 3, 1511, 5, 3,
       3, 23, 11, 3, 17, 3, 7, 13, 3, 3, 3, 1601, 5, 71, 3, 97, 3, 7, 3, 3, 3, 13, 3, 5, 7, 3,
       19, 41, 5, 317, 3, 3, 7, 3]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 8310097
      [1447, 421, 3, 5, 7, 3, 1489, 13, 3, 1553, 73, 3, 5, 3, 59, 3, 5, 337, 3, 1093, 31, 3, 7,
       3, 5, 3, 23, 3, 5, 71, 3, 11, 3, 7, 199, 3, 5, 3, 3, 5, 47, 3, 89, 1867, 3, 281, 19, 3,
       3, 5, 1367, 3, 7, 3, 11, 5, 3, 3, 3, 17, 13, 5, 3, 787, 3, 599, 3, 3, 3, 19, 3, 31, 5,
       3, 11, 37, 7, 5, 3, 3, 1999, 3]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 8707537
      [953, 7, 3, 5, 17, 3, 47, 23, 3, 13, 937, 3, 5, 3, 7, 3, 5, 11, 3, 17, 7, 3, 29, 3, 5, 3,
       11, 3, 5, 89, 3, 7, 3, 827, 223, 3, 5, 3, 3, 5, 509, 3, 79, 11, 3, 19, 17, 3, 3, 5, 7,
       3, 523, 3, 53, 5, 3, 3, 3, 59, 7, 5, 3, 31, 3, 73, 3, 3, 3, 29, 3, 2633, 5, 3, 1951, 7,
       19, 5, 3, 3, 13, 3]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 9675451
      [5, 29, 3, 59, 41, 3, 7, 331, 3, 11, 5, 3, 7, 3, 5, 3, 157, 239, 3, 23, 17, 3, 5, 3, 13,
       3, 5, 3, 359, 7, 3, 67, 3, 17, 5, 3, 19, 3, 3, 7, 353, 3, 47, 173, 3, 13, 5, 3, 3, 1361,
       11, 3, 13, 3, 7, 17, 3, 3, 3, 463, 5, 29, 3, 397, 3, 7, 3, 3, 3, 2417, 3, 5, 7, 3, 17,
       41, 5, 79, 3, 3, 7, 3]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 10631471
      [5, 3, 13, 11, 3, 5, 509, 3, 971, 17, 3, 2251, 3, 7, 5, 283, 557, 3, 5, 7, 3, 43, 3, 17,
       3, 239, 5, 19, 29, 3, 5, 11, 31, 3209, 3, 13, 3, 1579, 11, 811, 3, 5, 19, 3, 331, 13, 3,
       7, 29, 7, 3, 5, 3, 23, 11, 3, 179, 7, 5, 3, 3, 3, 19, 3, 5, 3, 7, 419, 5, 3, 11, 3, 3,
       7, 3, 3, 3, 3, 1019, 23, 3, 5]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 10861867
      [107, 73, 3, 5, 151, 3, 7, 13, 3, 11, 1619, 3, 5, 3, 17, 3, 5, 911, 3, 881, 167, 3, 47, 3,
       5, 3, 37, 3, 5, 7, 3, 23, 3, 409, 31, 3, 5, 3, 3, 5, 17, 3, 79, 19, 3, 883, 7, 3, 3, 5,
       11, 3, 37, 3, 7, 5, 3, 3, 3, 23, 13, 5, 3, 2269, 3, 7, 3, 3, 3, 599, 3, 53, 5, 3, 13,
       263, 11, 5, 3, 3, 7, 3]
      (by norm_num) (by norm_num) (by decide)
  · exact verify_tableTwo_prime 10894189
      [11, 373, 3, 103, 5, 3, 19, 337, 3, 5, 797, 3, 127, 3, 2441, 3, 7, 5, 3, 2777, 11, 3, 7,
       3, 23, 3, 251, 3, 11, 5, 3, 211, 3, 5, 67, 3, 17, 3, 3, 13, 5, 3, 23, 571, 3, 5, 11, 3,
       3, 19, 5, 3, 7, 3, 5, 191, 3, 3, 3, 19, 2293, 7, 3, 5, 3, 23, 3, 3, 3, 31, 3, 173, 907,
       3, 5, 2731, 7, 37, 3, 3, 5, 3]
      (by norm_num) (by norm_num) (by decide)

/-- The ten smallest odd integers `d` whose unique product-minimal prime set has size `3`, paired
with their product-minimal prime sets. -/
def tableThreeEntries : List (ℕ × Finset ℕ) :=
  [(27, {3, 5, 19}), (35, {3, 13, 19}), (51, {3, 5, 43}), (57, {3, 7, 47}), (65, {5, 7, 53}),
   (77, {3, 7, 67}), (87, {3, 5, 79}), (93, {3, 7, 83}), (95, {5, 7, 83}), (117, {3, 5, 109})]

/-- Explicit list expansion of `tableThreeEntries`. -/
theorem tableThreeEntries_def :
    tableThreeEntries =
      [(27, {3, 5, 19}), (35, {3, 13, 19}), (51, {3, 5, 43}), (57, {3, 7, 47}),
       (65, {5, 7, 53}), (77, {3, 7, 67}), (87, {3, 5, 79}), (93, {3, 7, 83}),
       (95, {5, 7, 83}), (117, {3, 5, 109})] := by rfl

private theorem props_of_three_prime_entry (p₁ p₂ p₃ d : ℕ)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hsum : p₁ + p₂ + p₃ = d) (hodd : Odd d) (hd : d ≤ 117)
    (hok : allSubsetsProdGe primesDesc117 d (p₁ * p₂ * p₃) 1 = true) :
    Odd d ∧ AdmitsDistinctPrimePartition d ∧
      minProdPrimeSet d = ({p₁, p₂, p₃} : Finset ℕ) ∧ ({p₁, p₂, p₃} : Finset ℕ).card = 3 := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    verify_three_prime_entry p₁ p₂ p₃ d hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ hsum hodd hd hok
  exact ⟨h1, h2, h4, h5⟩

/-- Every entry `(d, A)` in `tableThreeEntries` has `d` odd, `AdmitsDistinctPrimePartition d`,
`minProdPrimeSet d = A`, and `A.card = 3`. -/
theorem mem_tableThreeEntries_props {d : ℕ} {A : Finset ℕ} (h : (d, A) ∈ tableThreeEntries) :
    Odd d ∧ AdmitsDistinctPrimePartition d ∧ minProdPrimeSet d = A ∧ A.card = 3 := by
  rw [tableThreeEntries_def] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact props_of_three_prime_entry 3 5 19 27 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 3 13 19 35 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 3 5 43 51 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 3 7 47 57 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 5 7 53 65 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 3 7 67 77 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 3 5 79 87 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 3 7 83 93 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 5 7 83 95 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)
  · exact props_of_three_prime_entry 3 5 109 117 (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by decide)

private theorem not_admitsDistinctPrimePartition_one : ¬ AdmitsDistinctPrimePartition 1 := by
  intro h
  obtain ⟨_, A, hA, hsum⟩ := admitsDistinctPrimePartition_iff.mp h
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp at hsum
  · have hge2 := hA.two_le_setSum hne
    omega

private theorem card_minProdPrimeSet_of_prime {p : ℕ} (hp : p.Prime) :
    (minProdPrimeSet p).card = 1 := by
  have heq : minProdPrimeSet p = {p} := by
    simpa [setSum_singleton] using
      minProdPrimeSet_setSum_eq_self (isProductMinimal_singleton_of_prime hp)
        (Finset.singleton_nonempty p)
  rw [heq, Finset.card_singleton]

private theorem card_minProdPrimeSet_ne_three_of_odd_of_sub_two_prime {d : ℕ}
    (hodd : Odd d) (hp : (d - 2).Prime) (hadm : AdmitsDistinctPrimePartition d) :
    (minProdPrimeSet d).card ≠ 3 := by
  intro hcard
  have hd_mod : d % 2 = 1 := Nat.odd_iff.mp hodd
  have hd_ge5 : 5 ≤ d := by
    have hge2 : 2 ≤ d - 2 := hp.two_le
    omega
  have hne_two : 2 ≠ d - 2 := by omega
  have htwo_not : (2 : ℕ) ∉ ({d - 2} : Finset ℕ) := by simp [hne_two]
  have hB_prime : IsPrimeFinset ({2, d - 2} : Finset ℕ) := by
    simp [Nat.prime_two, hp]
  have hB_sum : setSum ({2, d - 2} : Finset ℕ) = d := by
    rw [show ({2, d - 2} : Finset ℕ) = insert 2 {d - 2} from rfl,
      setSum_insert htwo_not, setSum_singleton]
    omega
  have hB_prod : setProd ({2, d - 2} : Finset ℕ) = 2 * (d - 2) := by
    rw [show ({2, d - 2} : Finset ℕ) = insert 2 {d - 2} from rfl,
      setProd_insert htwo_not, setProd_singleton]
  let A : Finset ℕ := minProdPrimeSet d
  have hA_prime := isPrimeFinset_iff.mp (isPrimeFinset_minProdPrimeSet d)
  have hA_min : IsProductMinimal A := isProductMinimal_minProdPrimeSet hadm
  have hA_sum : setSum A = d := setSum_minProdPrimeSet hadm
  obtain ⟨x, y, z, hxy, hxz, hyz, hA_eq⟩ := Finset.card_eq_three.mp hcard
  have hx_not : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
  have hy_not : y ∉ ({z} : Finset ℕ) := by simp [hyz]
  have hxyz_sum : x + y + z = d := by
    rw [← hA_sum, show A = {x, y, z} from hA_eq,
      show ({x, y, z} : Finset ℕ) = insert x (insert y {z}) from rfl,
      setSum_insert hx_not, setSum_insert hy_not, setSum_singleton]
    ring
  have hxyz_prod : setProd A = x * y * z := by
    rw [show A = {x, y, z} from hA_eq,
      show ({x, y, z} : Finset ℕ) = insert x (insert y {z}) from rfl,
      setProd_insert hx_not, setProd_insert hy_not, setProd_singleton]
    ring
  have hx_prime : x.Prime := hA_prime x (hA_eq ▸ by simp)
  have hy_prime : y.Prime := hA_prime y (hA_eq ▸ by simp)
  have hz_prime : z.Prime := hA_prime z (hA_eq ▸ by simp)
  have hx_ne2 : x ≠ 2 := by
    rintro rfl
    have hy_odd : y % 2 = 1 := Nat.odd_iff.mp (hy_prime.odd_of_ne_two hxy.symm)
    have hz_odd : z % 2 = 1 := Nat.odd_iff.mp (hz_prime.odd_of_ne_two hxz.symm)
    omega
  have hy_ne2 : y ≠ 2 := by
    rintro rfl
    have hx_odd : x % 2 = 1 := Nat.odd_iff.mp (hx_prime.odd_of_ne_two hxy)
    have hz_odd : z % 2 = 1 := Nat.odd_iff.mp (hz_prime.odd_of_ne_two hyz.symm)
    omega
  have hz_ne2 : z ≠ 2 := by
    rintro rfl
    have hx_odd : x % 2 = 1 := Nat.odd_iff.mp (hx_prime.odd_of_ne_two hxz)
    have hy_odd : y % 2 = 1 := Nat.odd_iff.mp (hy_prime.odd_of_ne_two hyz)
    omega
  have hx_ge3 : 3 ≤ x := lt_of_le_of_ne hx_prime.two_le hx_ne2.symm
  have hy_ge3 : 3 ≤ y := lt_of_le_of_ne hy_prime.two_le hy_ne2.symm
  have hz_ge3 : 3 ≤ z := lt_of_le_of_ne hz_prime.two_le hz_ne2.symm
  have hprod_le : setProd A ≤ setProd ({2, d - 2} : Finset ℕ) :=
    hA_min.setProd_le hB_prime (hB_sum.trans hA_sum.symm)
  rw [hxyz_prod, hB_prod] at hprod_le
  let a : ℕ := x - 3
  let b : ℕ := y - 3
  let c : ℕ := z - 3
  have hexp : x * y * z =
      a * b * c + 3 * (a * b + b * c + c * a) + 9 * (a + b + c) + 27 := by
    have hx_eq : x = a + 3 := by omega
    have hy_eq : y = b + 3 := by omega
    have hz_eq : z = c + 3 := by omega
    rw [hx_eq, hy_eq, hz_eq]
    ring
  have hd_sub : d - 2 = a + b + c + 7 := by omega
  omega

private def oddTrichotomyBool (d : ℕ) : Bool :=
  !(decide (d ≤ 117) && decide (d % 2 = 1)) ||
    decide (d = 1) || decide d.Prime || decide (d - 2).Prime ||
    decide (d ∈ [27, 35, 51, 57, 65, 77, 87, 93, 95, 117])

private theorem oddTrichotomy_bin : allBinRange oddTrichotomyBool 7 0 = true := by decide

private theorem odd_le_117_trichotomy {d : ℕ} (hd : d ≤ 117) (hmod : d % 2 = 1) :
    d = 1 ∨ d.Prime ∨ (d - 2).Prime ∨
      d ∈ [27, 35, 51, 57, 65, 77, 87, 93, 95, 117] := by
  have hstep := (allBinRange_eq_true_iff oddTrichotomyBool 7 0).mp oddTrichotomy_bin d (by omega)
  simp only [Nat.zero_add, oddTrichotomyBool, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not, or_assoc] at hstep
  rcases hstep with hnot | hrest
  · exact absurd hmod (hnot hd)
  · exact hrest

/-- For every `d ≤ 117`, `d` is an odd integer admitting a distinct-prime partition whose
product-minimal prime set has cardinality `3` if and only if `d` is one of the ten first
coordinates of `tableThreeEntries`. -/
theorem odd_card_minProdPrimeSet_eq_three_iff_mem_tableThreeEntries {d : ℕ} (hd : d ≤ 117) :
    (Odd d ∧ AdmitsDistinctPrimePartition d ∧ (minProdPrimeSet d).card = 3) ↔
      d ∈ tableThreeEntries.map Prod.fst := by
  refine ⟨fun ⟨hodd, hadm, hcard⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases odd_le_117_trichotomy hd (Nat.odd_iff.mp hodd) with rfl | hp | hp2 | hlist
    · exact absurd hadm not_admitsDistinctPrimePartition_one
    · have h1 := card_minProdPrimeSet_of_prime hp
      omega
    · exact absurd hcard (card_minProdPrimeSet_ne_three_of_odd_of_sub_two_prime hodd hp2 hadm)
    · rw [tableThreeEntries_def]
      simpa using hlist
  · obtain ⟨⟨d', A⟩, hpair, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hodd, hadm, hmin, hcard⟩ := mem_tableThreeEntries_props hpair
    exact ⟨hodd, hadm, hmin.symm ▸ hcard⟩

/-- The smallest odd integer whose product-minimal prime set has cardinality `3` is `27`, with
unique product-minimal prime set `{3, 5, 19}`. -/
theorem least_odd_card_minProdPrimeSet_eq_three :
    Odd 27 ∧ AdmitsDistinctPrimePartition 27 ∧
      minProdPrimeSet 27 = ({3, 5, 19} : Finset ℕ) ∧ (minProdPrimeSet 27).card = 3 ∧
      ∀ d < 27, ¬ (Odd d ∧ AdmitsDistinctPrimePartition d ∧ (minProdPrimeSet d).card = 3) := by
  have h27 : (27, ({3, 5, 19} : Finset ℕ)) ∈ tableThreeEntries := by
    rw [tableThreeEntries_def]
    simp
  obtain ⟨hodd, hadm, hmin, hcard⟩ := mem_tableThreeEntries_props h27
  refine ⟨hodd, hadm, hmin, hmin.symm ▸ hcard, fun d hd hprop ↦ ?_⟩
  have hmem :=
    (odd_card_minProdPrimeSet_eq_three_iff_mem_tableThreeEntries (by omega : d ≤ 117)).mp hprop
  rw [tableThreeEntries_def] at hmem
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

end Papers.arxiv_2610_19534
