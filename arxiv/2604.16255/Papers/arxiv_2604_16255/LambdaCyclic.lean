/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric functions on eventually constant cyclic graphs", arXiv:2604.16255,
   https://arxiv.org/abs/2604.16255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16255.EventuallyCyclic
public import Papers.arxiv_2604_16255.EventuallyConstant

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multisymmetric Polynomials and Enumeration of Eventually λ-Cyclic Functions

Formalizes the ratio identities, generating function, and cardinality formulas for eventually
$\lambda$-cyclic cyclic $k$-tuples, the cycle-partition classification of all cyclic $k$-tuples
on nonempty finite sets, the $(m, n, 2)$ combinatorial decomposition into eventually constant
triples, two $3$-cycles, and one $6$-cycle, and the concrete witnesses from Figure 8.

## Main declarations

- `Papers.arxiv_2604_16255.lamDivisor`, `Papers.arxiv_2604_16255.lamDivisor_def`,
  `Papers.arxiv_2604_16255.lamDivisor_pos`,
  `Papers.arxiv_2604_16255.lamDivisor_dvd_factorial`,
  `Papers.arxiv_2604_16255.lamDivisor_dvd_factorial_pow`
- `Papers.arxiv_2604_16255.ecLamPoly_eq_ratio_ecNPoly`,
  `Papers.arxiv_2604_16255.ecLamPoly_rat_eq_ratio_ecNPoly`,
  `Papers.arxiv_2604_16255.card_eventuallyLamCyclicSet_eq_ratio`,
  `Papers.arxiv_2604_16255.card_eventuallyLamCyclicSet_rat_eq_ratio`
- `Papers.arxiv_2604_16255.ecLamPoly_eq_multisymm_mul`,
  `Papers.arxiv_2604_16255.ecLamPoly_eq_multisymm`,
  `Papers.arxiv_2604_16255.ecLamPoly_eq_of_exists_card_eq_mul`,
  `Papers.arxiv_2604_16255.ecLamPoly_eq_of_exists_card_eq`,
  `Papers.arxiv_2604_16255.ecLamPoly_eq_zero_of_exists_card_lt`,
  `Papers.arxiv_2604_16255.card_eventuallyLamCyclicSet_mul`,
  `Papers.arxiv_2604_16255.card_eventuallyLamCyclicSet`,
  `Papers.arxiv_2604_16255.card_eventuallyLamCyclicSet_algebraic_mul`,
  `Papers.arxiv_2604_16255.card_eventuallyLamCyclicSet_algebraic`,
  `Papers.arxiv_2604_16255.lambda_cyclic_generating_function`
- `Papers.arxiv_2604_16255.exists_isEventuallyLamCyclic`,
  `Papers.arxiv_2604_16255.isEventuallyLamCyclic_unique`
- `Papers.arxiv_2604_16255.partitionOneOne`, `Papers.arxiv_2604_16255.card_ec_m_n_2`,
  `Papers.arxiv_2604_16255.card_ec_m_n_2_int`,
  `Papers.arxiv_2604_16255.fig00008LeftTuple`,
  `Papers.arxiv_2604_16255.fig00008_left_witness`,
  `Papers.arxiv_2604_16255.fig00008RightTuple`,
  `Papers.arxiv_2604_16255.fig00008_right_witness`

## Source correspondence

`main.tex` (`arXiv:2604.16255`) and `fig_00008.tex`:
- §1 (`L463-473`): `lamDivisor`, `ecLamPoly_eq_ratio_ecNPoly`,
  `card_eventuallyLamCyclicSet_eq_ratio`, `exists_isEventuallyLamCyclic`.
- §5.1 (`L1474-1533`): `lamDivisor_dvd_factorial`, `ecLamPoly_eq_multisymm`,
  `card_eventuallyLamCyclicSet`, `lambda_cyclic_generating_function`.
- §5.2 (`L1545-1568`) and `fig_00008.tex`: `card_ec_m_n_2`, `fig00008_left_witness`,
  `fig00008_right_witness`.

## Formalization Notes

None in §5.1–§5.2; for `m = 1` or `n = 1` in `card_ec_m_n_2`, the double sums over
`Finset.Icc 1 (m - 1)` and `Finset.Icc 1 (n - 1)` are empty (`0`), and boundary cases with
`∃ j, |X j| = N` in Proposition `lambda_cyclic_generating_function` are handled separately.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2604_16255

section RatiosAndGeneratingFunction

/-- Cycle-type centralizer divisor `∏_{l=1}^N l^{m_l} m_l!` attached to a partition
`lam : Nat.Partition N`. -/
def lamDivisor {N : ℕ} (lam : Nat.Partition N) : ℕ :=
  ∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)!

/-- Definitional expansion of `lamDivisor`. -/
theorem lamDivisor_def {N : ℕ} (lam : Nat.Partition N) :
    lamDivisor lam = ∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)! := by
  rfl

/-- `lamDivisor lam` is strictly positive for every partition `lam`. -/
theorem lamDivisor_pos {N : ℕ} (lam : Nat.Partition N) : 0 < lamDivisor lam :=
  Finset.prod_pos fun _ hl ↦ mul_pos (pow_pos (Finset.mem_Icc.mp hl).1 _) (Nat.factorial_pos _)

/-- For `0 < N`, the indiscrete partition `(N)` has `lamDivisor (.indiscrete N) = N`. -/
theorem lamDivisor_indiscrete {N : ℕ} (hN : 0 < N) :
    lamDivisor (Nat.Partition.indiscrete N) = N := by
  rw [lamDivisor_def, Nat.Partition.indiscrete_parts hN.ne',
    Finset.prod_eq_single N (fun l _ hl ↦ by simp [hl])
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) hmem)]
  simp

private lemma partition_filter_not_two_le {N : ℕ} (lam : Nat.Partition N) :
    lam.parts.filter (fun a ↦ ¬ 2 ≤ a) = Multiset.replicate (lam.parts.count 1) 1 := by
  ext x
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx1]
  by_cases hx2 : 2 ≤ x
  · exact Multiset.count_filter_of_neg (by omega)
  · exact Multiset.count_eq_zero.mpr fun hx ↦ by
      have := lam.parts_pos (Multiset.mem_filter.mp hx).1
      omega

private lemma partition_sum_filter_add_count_one {N : ℕ} (lam : Nat.Partition N) :
    (lam.parts.filter (2 ≤ ·)).sum + lam.parts.count 1 = N := by
  have h := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) lam.parts)
  rwa [partition_filter_not_two_le, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    mul_one, lam.parts_sum] at h

/-- `lamDivisor lam` divides `N !` for every partition `lam : Nat.Partition N`. -/
theorem lamDivisor_dvd_factorial {N : ℕ} (lam : Nat.Partition N) : lamDivisor lam ∣ N ! := by
  classical
  let m := lam.parts.filter (2 ≤ ·)
  have hpart := partition_sum_filter_add_count_one lam
  have hmcond : m.sum ≤ Fintype.card (Fin N) ∧ ∀ a ∈ m, 2 ≤ a := by
    rw [Fintype.card_fin]
    exact ⟨by dsimp [m]; omega, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
  have hprod :
      lamDivisor lam = (N - m.sum)! * m.prod * ∏ n ∈ m.toFinset, (m.count n)! := by
    rw [lamDivisor_def]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hm0 : m = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
        have := (Multiset.le_sum_of_mem (Multiset.mem_filter.mp ha).1).trans_eq lam.parts_sum
        have := (Multiset.mem_filter.mp ha).2
        omega
      simp [m, hm0]
    · have hsub : m.toFinset ⊆ Finset.Icc 2 N := fun n hn ↦
        let ⟨h1, h2⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hn)
        Finset.mem_Icc.mpr ⟨h2, (Multiset.le_sum_of_mem h1).trans_eq lam.parts_sum⟩
      rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) from Finset.ext fun l ↦ by
          simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), one_pow, one_mul,
        show lam.parts.count 1 = N - m.sum from by dsimp [m]; omega,
        Finset.prod_congr rfl fun l hl ↦ by
          rw [← Multiset.count_filter_of_pos (Finset.mem_Icc.mp hl).1],
        Finset.prod_mul_distrib,
        (Finset.prod_subset hsub fun l _ hl ↦ by
          rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hl), pow_zero]).symm.trans
          (Finset.prod_multiset_count m).symm,
        (Finset.prod_subset hsub fun l _ hl ↦ by
          rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hl),
            Nat.factorial_zero]).symm,
        mul_assoc]
  have hperm := Equiv.Perm.card_of_cycleType_mul_eq (Fin N) m
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmcond h), Fintype.card_fin] at hperm
  exact ⟨(Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ σ.cycleType = m).card,
    by rw [mul_comm, ← hprod] at hperm; exact hperm.symm⟩

/-- For `k ≥ 1`, `lamDivisor lam` divides `(N !) ^ k`. -/
theorem lamDivisor_dvd_factorial_pow {k N : ℕ} [NeZero k] (lam : Nat.Partition N) :
    lamDivisor lam ∣ (N !) ^ k :=
  dvd_pow (lamDivisor_dvd_factorial lam) (NeZero.ne k)

/-- Polynomial ratio identity `lamDivisor lam • ecLamPoly X lam = N • ecNPoly X N` (`L1510`). -/
theorem ecLamPoly_eq_ratio_ecNPoly {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) :
    lamDivisor lam • ecLamPoly X lam = N • ecNPoly X N := by
  rw [lamDivisor_def]
  exact plambda_pn_ratio_nsmul X hN lam

/-- Rational generating-function ratio
`P_λ(x) = (N / lamDivisor lam) * P_N(x)` in `MvPolynomial (Σ i, X i) ℚ` (`L469`, `L1510`). -/
theorem ecLamPoly_rat_eq_ratio_ecNPoly {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) :
    MvPolynomial.map (Int.castRingHom ℚ) (ecLamPoly X lam) =
      MvPolynomial.C ((N : ℚ) / (lamDivisor lam : ℚ)) *
        MvPolynomial.map (Int.castRingHom ℚ) (ecNPoly X N) := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) (ecLamPoly_eq_ratio_ecNPoly X hN lam)
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  have hd : (lamDivisor lam : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lamDivisor_pos lam).ne'
  have hmul : MvPolynomial.C (lamDivisor lam : ℚ) *
      MvPolynomial.map (Int.castRingHom ℚ) (ecLamPoly X lam) =
      MvPolynomial.C (N : ℚ) * MvPolynomial.map (Int.castRingHom ℚ) (ecNPoly X N) := by
    simpa only [MvPolynomial.C_eq_natCast] using h
  have hinv := congrArg (fun p ↦ MvPolynomial.C ((lamDivisor lam : ℚ)⁻¹) * p) hmul
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul,
    mul_comm ((lamDivisor lam : ℚ)⁻¹), ← div_eq_mul_inv] using hinv

/-- Cardinality ratio identity
`lamDivisor lam * (eventuallyLamCyclicSet X lam).card = N * (eventuallyNCyclicSet X N).card`
(`L1510`). -/
theorem card_eventuallyLamCyclicSet_eq_ratio {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) :
    lamDivisor lam * (eventuallyLamCyclicSet X lam).card =
      N * (eventuallyNCyclicSet X N).card := by
  rw [lamDivisor_def]
  exact card_eventuallyLamCyclic_ratio_mul X hN lam

/-- Rational cardinality ratio
`#EC(λ) = (N / lamDivisor lam) * #EC(N)` (`L469`, `L1510`). -/
theorem card_eventuallyLamCyclicSet_rat_eq_ratio {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) :
    ((eventuallyLamCyclicSet X lam).card : ℚ) =
      ((N : ℚ) / (lamDivisor lam : ℚ)) * ((eventuallyNCyclicSet X N).card : ℚ) := by
  have hd : (lamDivisor lam : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lamDivisor_pos lam).ne'
  have hq : (lamDivisor lam : ℚ) * ((eventuallyLamCyclicSet X lam).card : ℚ) =
      (N : ℚ) * ((eventuallyNCyclicSet X N).card : ℚ) := by
    exact_mod_cast card_eventuallyLamCyclicSet_eq_ratio X hN lam
  rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm]
  exact hq

/-- Cleared-denominator multisymmetric polynomial formula for `ecLamPoly X lam` (`L1515–1523`)
when `0 < N` and every component has cardinality at least `N + 1`. -/
theorem ecLamPoly_eq_multisymm_mul {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    (lamDivisor lam : ℤ) * ecLamPoly X lam =
      (((N ! : ℤ) ^ k : ℤ) : MvPolynomial (Σ l, X l) ℤ) *
        (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
          ((N : ℤ) + 1) ^ k * ∏ j : Fin k, compEsymm X j ℤ (N + 1)) := by
  have hratio : ((lamDivisor lam : ℤ) : MvPolynomial (Σ l, X l) ℤ) * ecLamPoly X lam =
      (N : ℤ) * ecNPoly X N := by
    simpa [nsmul_eq_mul] using ecLamPoly_eq_ratio_ecNPoly X hN lam
  rw [hratio, ecNPoly_eq_multisymm X hN hcard, ← mul_assoc, ← mul_assoc]
  congr 2
  have hdvd : (N : ℤ) ∣ (N ! : ℤ) ^ k := by
    exact_mod_cast dvd_pow (Nat.dvd_factorial hN le_rfl) (NeZero.ne k)
  rw [← Int.cast_mul, Int.mul_ediv_cancel' hdvd]

private lemma cancel_lamDivisor_mvPoly {k N : ℕ} [NeZero k] (σ : Type*) (lam : Nat.Partition N)
    {p rest : MvPolynomial σ ℤ}
    (hmul : (lamDivisor lam : ℤ) * p = (((N ! : ℤ) ^ k : ℤ) : MvPolynomial σ ℤ) * rest) :
    p = (((N ! : ℤ) ^ k / (lamDivisor lam : ℤ) : ℤ) : MvPolynomial σ ℤ) * rest := by
  have hdvd : (lamDivisor lam : ℤ) ∣ (N ! : ℤ) ^ k := by
    exact_mod_cast lamDivisor_dvd_factorial_pow (k := k) lam
  have hne : ((lamDivisor lam : ℤ) : MvPolynomial σ ℤ) ≠ 0 := fun h ↦
    (lamDivisor_pos lam).ne' (Int.ofNat.inj (by simpa using congrArg (MvPolynomial.eval 0) h))
  refine mul_left_cancel₀ hne ?_
  rw [hmul, ← mul_assoc, ← Int.cast_mul, Int.mul_ediv_cancel' hdvd]

/-- Exact multisymmetric polynomial formula for `ecLamPoly X lam` (`L1515–1523`) when `0 < N` and
every component has cardinality at least `N + 1`, using the exact integer quotient
`(N ! : ℤ) ^ k / (lamDivisor lam : ℤ)`. -/
theorem ecLamPoly_eq_multisymm {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    ecLamPoly X lam =
      (((N ! : ℤ) ^ k / (lamDivisor lam : ℤ) : ℤ) : MvPolynomial (Σ i, X i) ℤ) *
        (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
          ((N : ℤ) + 1) ^ k * ∏ j : Fin k, compEsymm X j ℤ (N + 1)) := by
  rw [mul_assoc]
  exact cancel_lamDivisor_mvPoly (Σ i, X i) lam
    (by simpa [mul_assoc] using ecLamPoly_eq_multisymm_mul X hN lam hcard)

/-- Cleared-denominator boundary weight formula for `ecLamPoly X lam` when `0 < N`, every
component has cardinality at least `N`, and some component has cardinality equal to `N`. -/
theorem ecLamPoly_eq_of_exists_card_eq_mul {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N ≤ Fintype.card (X i))
    (hj : ∃ j : Fin k, Fintype.card (X j) = N) :
    (lamDivisor lam : ℤ) * ecLamPoly X lam =
      (((N ! : ℤ) ^ k : ℤ) : MvPolynomial (Σ l, X l) ℤ) *
        ∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - N) * compEsymm X i ℤ N := by
  have hratio : ((lamDivisor lam : ℤ) : MvPolynomial (Σ l, X l) ℤ) * ecLamPoly X lam =
      (N : ℤ) * ecNPoly X N := by
    simpa [nsmul_eq_mul] using ecLamPoly_eq_ratio_ecNPoly X hN lam
  rw [hratio, ecNPoly_eq_of_exists_card_eq X hN hcard hj, ← mul_assoc]
  congr 1
  have hNfac : N * ((N !) ^ (k - 1) * (N - 1)!) = (N !) ^ k := by
    have hk : k = (k - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos k)).symm
    rw [mul_left_comm, Nat.mul_factorial_pred hN.ne', ← pow_succ, ← hk]
  have hz : ((N : ℤ) * (((N !) ^ (k - 1) * (N - 1)! : ℕ) : ℤ)) = (N ! : ℤ) ^ k := by
    exact_mod_cast hNfac
  rw [← Int.cast_mul, hz]

/-- Exact boundary weight formula for `ecLamPoly X lam` when `0 < N`, every component has
cardinality at least `N`, and some component has cardinality equal to `N`. -/
theorem ecLamPoly_eq_of_exists_card_eq {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N ≤ Fintype.card (X i))
    (hj : ∃ j : Fin k, Fintype.card (X j) = N) :
    ecLamPoly X lam =
      (((N ! : ℤ) ^ k / (lamDivisor lam : ℤ) : ℤ) : MvPolynomial (Σ i, X i) ℤ) *
        ∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - N) * compEsymm X i ℤ N :=
  cancel_lamDivisor_mvPoly (Σ i, X i) lam (ecLamPoly_eq_of_exists_card_eq_mul X hN lam hcard hj)

/-- When some component has cardinality strictly less than `N`, `eventuallyLamCyclicSet X lam`
is empty and `ecLamPoly X lam` vanishes. -/
theorem ecLamPoly_eq_zero_of_exists_card_lt {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N)
    (hj : ∃ j : Fin k, Fintype.card (X j) < N) :
    eventuallyLamCyclicSet X lam = ∅ ∧ ecLamPoly X lam = 0 := by
  obtain ⟨j, hj⟩ := hj
  have hnc : nChoiceSets X N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun U hU ↦ by
    have hcardU := (isNChoiceSet_def N U).mp ((mem_nChoiceSets N U).mp hU) j
    have hle : (compSlice U j).card ≤ Fintype.card (X j) := Finset.card_le_univ _
    omega
  have hev : eventuallyLamCyclicSet X lam = ∅ := by
    rw [eventuallyLamCyclicSet_eq_biUnion, hnc, Finset.biUnion_empty]
  exact ⟨hev, by rw [ecLamPoly_def, hev, Finset.sum_empty]⟩

/-- Cleared-denominator cardinality formula for `eventuallyLamCyclicSet X lam` (`L1525`) when
`0 < N` and every component has cardinality at least `N + 1`. -/
theorem card_eventuallyLamCyclicSet_mul {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    lamDivisor lam * (eventuallyLamCyclicSet X lam).card =
      (∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - (N + 1)) *
        ((Fintype.card (X i))! / (Fintype.card (X i) - N)!)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N)) := by
  rw [card_eventuallyLamCyclicSet_eq_ratio X hN lam,
    mul_card_eventuallyNCyclicSet_factorial X hN hcard]

/-- Integer cardinality formula for `eventuallyLamCyclicSet X lam` (`L1525`) when `0 < N` and
every component has cardinality at least `N + 1`. -/
theorem card_eventuallyLamCyclicSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    ((eventuallyLamCyclicSet X lam).card : ℤ) =
      ((∏ i : Fin k, (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1)) *
        (((Fintype.card (X i))! / (Fintype.card (X i) - N)! : ℕ) : ℤ)) *
        (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N))) / (lamDivisor lam : ℤ) := by
  have hle : ∏ j : Fin k, (Fintype.card (X j) - N) ≤ ∏ j : Fin k, Fintype.card (X j) :=
    Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ _
  have hsub : ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N) =
      ∏ j : Fin k, ((Fintype.card (X j) - N : ℕ) : ℤ) :=
    Finset.prod_congr rfl fun j _ ↦ (Nat.cast_sub (by have := hcard j; omega)).symm
  have h := congrArg (Nat.cast (R := ℤ)) (card_eventuallyLamCyclicSet_mul X hN lam hcard)
  push_cast [Nat.cast_sub hle] at h
  rw [← hsub] at h
  exact Int.eq_ediv_of_mul_eq_right (Nat.cast_ne_zero.mpr (lamDivisor_pos lam).ne') h

/-- Natural-number cardinality formula for `eventuallyLamCyclicSet X lam` (`L1525`) when `0 < N`
and every component has cardinality at least `N + 1`. -/
theorem card_eventuallyLamCyclicSet_nat {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    (eventuallyLamCyclicSet X lam).card =
      ((∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - (N + 1)) *
        ((Fintype.card (X i))! / (Fintype.card (X i) - N)!)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N))) /
        lamDivisor lam :=
  Nat.eq_div_of_mul_eq_right (lamDivisor_pos lam).ne'
    (card_eventuallyLamCyclicSet_mul X hN lam hcard)

/-- Cleared-denominator algebraic cardinality identity for `eventuallyLamCyclicSet X lam` valid
for all `0 < N` and `∀ i, N ≤ Fintype.card (X i)`, including boundary components of size `N`. -/
theorem card_eventuallyLamCyclicSet_algebraic_mul {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N ≤ Fintype.card (X i)) :
    lamDivisor lam * (eventuallyLamCyclicSet X lam).card =
      (∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - N) *
        ((Fintype.card (X i) - 1)! / (Fintype.card (X i) - N)!)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N)) := by
  rw [card_eventuallyLamCyclicSet_eq_ratio X hN lam,
    card_eventuallyNCyclicSet_algebraic_mul X hN hcard]

/-- Algebraic cardinality formula for `eventuallyLamCyclicSet X lam` valid for all `0 < N` and
`∀ i, N ≤ Fintype.card (X i)`, including boundary components of size `N`. -/
theorem card_eventuallyLamCyclicSet_algebraic {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N ≤ Fintype.card (X i)) :
    (eventuallyLamCyclicSet X lam).card =
      ((∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - N) *
        ((Fintype.card (X i) - 1)! / (Fintype.card (X i) - N)!)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N))) /
        lamDivisor lam :=
  Nat.eq_div_of_mul_eq_right (lamDivisor_pos lam).ne'
    (card_eventuallyLamCyclicSet_algebraic_mul X hN lam hcard)

/-- **Proposition (`lambda_cyclic_generating_function`, `L1513–1530`)**: generating polynomial
`ecLamPoly X lam` and cardinality `#EC(λ)` of eventually $\lambda$-cyclic $k$-tuples when `0 < N`
and `∀ i, N + 1 ≤ Fintype.card (X i)`. -/
theorem lambda_cyclic_generating_function {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    ecLamPoly X lam =
      (((N ! : ℤ) ^ k / (lamDivisor lam : ℤ) : ℤ) : MvPolynomial (Σ i, X i) ℤ) *
        (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
          ((N : ℤ) + 1) ^ k * ∏ j : Fin k, compEsymm X j ℤ (N + 1)) ∧
      ((eventuallyLamCyclicSet X lam).card : ℤ) =
        ((∏ i : Fin k, (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1)) *
          (((Fintype.card (X i))! / (Fintype.card (X i) - N)! : ℕ) : ℤ)) *
          (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
            ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N))) / (lamDivisor lam : ℤ) :=
  ⟨ecLamPoly_eq_multisymm X hN lam hcard, card_eventuallyLamCyclicSet X hN lam hcard⟩

end RatiosAndGeneratingFunction

section ClassificationByCyclePartition

private lemma image_iterate_stabilizes {α : Type*} [Fintype α] [DecidableEq α] (φ : α → α) :
    ∀ r ≥ Fintype.card α, Finset.univ.image (φ^[r]) = Finset.univ.image (φ^[Fintype.card α]) :=
  fun r hr ↦ by
    let I n : Finset α := Finset.univ.image (φ^[n])
    have hstep n : I (n + 1) = (I n).image φ := by
      dsimp [I]; rw [Finset.image_image]; congr 1; exact Function.iterate_succ' φ n
    have hsub n : I (n + 1) ⊆ I n := Finset.image_subset_iff.mpr fun z _ ↦
      Finset.mem_image.mpr ⟨φ z, Finset.mem_univ _, (Function.iterate_succ_apply φ n z).symm⟩
    have hstab m d (hm : I (m + 1) = I m) : I (m + d) = I m := by
      induction d with
      | zero => rfl
      | succ d ih => rw [← add_assoc, hstep, ih, ← hstep, hm]
    obtain ⟨m, hm, hmeq⟩ : ∃ m ≤ Fintype.card α, I (m + 1) = I m := by
      by_contra h
      push Not at h
      have hdrop m (hm : m ≤ Fintype.card α + 1) : (I m).card + m ≤ Fintype.card α := by
        induction m with
        | zero => simp [I]
        | succ m ih =>
          have := Finset.card_lt_card (lt_of_le_of_ne (hsub m) (h m (by omega)))
          have := ih (by omega); omega
      have := hdrop (Fintype.card α + 1) le_rfl; omega
    change I r = I (Fintype.card α)
    rw [← Nat.add_sub_cancel' (hm.trans hr), hstab _ _ hmeq, ← Nat.add_sub_cancel' hm,
      hstab _ _ hmeq]

/-- **Classification by cycle partition (`L473`)**: when every component `X i` is nonempty,
every cyclic $k$-tuple `f : CyclicTuple X` is eventually $\lambda$-cyclic for some `N ≥ 1` and
some partition `lam : Nat.Partition N`. -/
theorem exists_isEventuallyLamCyclic {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (f : CyclicTuple X) :
    ∃ N : ℕ, 0 < N ∧ ∃ lam : Nat.Partition N, IsEventuallyLamCyclic lam f := by
  let U₀ : Finset (X 0) := Finset.univ.image ((compFirst f)^[Fintype.card (X 0)])
  have hU₀ne : U₀.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  have himg : U₀.image (compFirst f) = U₀ := by
    dsimp [U₀]
    rw [Finset.image_image, ← Function.iterate_succ']
    exact image_iterate_stabilizes (compFirst f) _ (Nat.le_succ _)
  let φ₀ (y : U₀) : U₀ :=
    ⟨compFirst f y.1, (Finset.ext_iff.mp himg (compFirst f y.1)).mp
      (Finset.mem_image_of_mem _ y.2)⟩
  let σ : Equiv.Perm U₀ :=
    Equiv.ofBijective φ₀ ((Fintype.bijective_iff_surjective_and_card φ₀).mpr
      ⟨fun ⟨y, hy⟩ ↦ let ⟨z, hz, hzy⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
        ⟨⟨z, hz⟩, Subtype.ext hzy⟩, rfl⟩)
  refine ⟨Fintype.card U₀, ?_, σ.partition, ?_⟩
  · rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hU₀ne
  · rw [isEventuallyLamCyclic_def]
    exact ⟨U₀, (Fintype.card_coe U₀).symm, Fintype.card (X 0),
      image_iterate_stabilizes (compFirst f), σ, fun _ ↦ rfl, Equiv.Perm.fullCycleType_def σ⟩

/-- Uniqueness of the cycle partition `(N, lam)` of a cyclic $k$-tuple: if `f` is eventually
`lam₁`-cyclic and eventually `lam₂`-cyclic, then `lam₁.parts = lam₂.parts` (hence `N₁ = N₂`). -/
theorem isEventuallyLamCyclic_unique {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N₁ N₂ : ℕ}
    {lam₁ : Nat.Partition N₁} {lam₂ : Nat.Partition N₂} {f : CyclicTuple X}
    (h₁ : IsEventuallyLamCyclic lam₁ f) (h₂ : IsEventuallyLamCyclic lam₂ f) :
    lam₁.parts = lam₂.parts := by
  obtain ⟨U₁, -, m₁, hm₁, σ₁, hσ₁, hft₁⟩ := (isEventuallyLamCyclic_def lam₁ f).mp h₁
  obtain ⟨U₂, -, m₂, hm₂, σ₂, hσ₂, hft₂⟩ := (isEventuallyLamCyclic_def lam₂ f).mp h₂
  have hUeq : U₁ = U₂ :=
    (hm₁ (max m₁ m₂) (le_max_left _ _)).symm.trans (hm₂ (max m₁ m₂) (le_max_right _ _))
  subst hUeq
  have hσ : σ₁ = σ₂ := Equiv.ext fun u ↦ Subtype.ext ((hσ₁ u).trans (hσ₂ u).symm)
  rw [← hft₁, hσ, hft₂]

end ClassificationByCyclePartition

section EventuallyLamCyclicTriples

/-- The integer partition `(1, 1)` of `2`, corresponding to two fixed points of `compFirst`
(two `3`-cycles in a `3`-component cyclic system). -/
def partitionOneOne : Nat.Partition 2 :=
  Nat.Partition.ofSums 2 {1, 1} (by decide)

/-- Multiset of parts of `partitionOneOne`. -/
@[simp]
theorem partitionOneOne_parts : partitionOneOne.parts = {1, 1} := by
  rw [partitionOneOne]
  exact (Nat.Partition.ofSums_parts 2 {1, 1} (by decide)).trans (by decide)

/-- Cycle-type centralizer divisor of `partitionOneOne` equals `2`. -/
@[simp]
theorem lamDivisor_partitionOneOne : lamDivisor partitionOneOne = 2 := by
  rw [lamDivisor_def, partitionOneOne_parts]; decide

private lemma partition_two_eq (lam : Nat.Partition 2) :
    lam = partitionOneOne ∨ lam = Nat.Partition.indiscrete 2 := by
  rw [Nat.Partition.ext_iff, Nat.Partition.ext_iff, partitionOneOne_parts,
    Nat.Partition.indiscrete_parts (by decide)]
  by_cases h2 : 2 ∈ lam.parts
  · right
    have hsum := congrArg Multiset.sum (Multiset.cons_erase h2)
    rw [lam.parts_sum, Multiset.sum_cons] at hsum
    have herase : lam.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := lam.parts_pos (Multiset.mem_of_mem_erase hx)
      have := Multiset.le_sum_of_mem hx
      omega
    rw [← Multiset.cons_erase h2, herase]
    rfl
  · left
    have hrep := (Multiset.eq_replicate_card (a := 1)).mpr fun x hx ↦ by
      have := lam.parts_pos hx
      have := lam.le_of_mem_parts hx
      have : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
      omega
    have hcard : lam.parts.card = 2 := by
      have hsum := congrArg Multiset.sum hrep
      rw [lam.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum; exact hsum.symm
    rw [hrep, hcard]; decide

private lemma compFirst_fin3 {X : Fin 3 → Type*} (f : CyclicTuple X) (x : X 0) :
    compFirst f x = f 2 (f 1 (f 0 x)) :=
  eq_of_heq (Sigma.mk.inj_iff.mp (show (⟨0, compFirst f x⟩ : Σ i : Fin 3, X i) =
    ⟨0, f 2 (f 1 (f 0 x))⟩ by
      rw [sigma_compFirst f x, Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_one, toEndo_apply, toEndo_apply, toEndo_apply]; rfl)).2

/-- Closed-form cardinality `|(a, b, 1)| = a * b ^ a` for eventually constant triples when `1 ≤ a`
and `1 ≤ b`. -/
theorem card_ec_a_b_1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (eventuallyConstantSet (fun i : Fin 3 ↦ Fin (![a, b, 1] i))).card = a * b ^ a := by
  let Y : Fin 3 → Type := fun i ↦ Fin (![a, b, 1] i)
  have hc0 : Fintype.card (Y 0) = a := Fintype.card_fin a
  have hc1 : Fintype.card (Y 1) = b := Fintype.card_fin b
  have hc2 : Fintype.card (Y 2) = 1 := Fintype.card_fin 1
  have hne : ∀ i : Fin 3, 1 ≤ Fintype.card (Y i) := fun i ↦ by
    fin_cases i <;> first
      | exact ha.trans_eq hc0.symm | exact hb.trans_eq hc1.symm | exact le_of_eq hc2.symm
  rw [card_ec_k3 Y hne, hc0, hc1, hc2]
  have hterm : a * b + b * 1 + 1 * a - (a + b + 1) + 1 = a * b := by
    have h1 : 1 ≤ a * b := Nat.mul_pos ha hb; omega
  rw [Nat.sub_self, pow_zero, one_pow, one_mul, mul_one, hterm, mul_left_comm, ← pow_succ,
    Nat.sub_add_cancel ha]

private def cyclicTupleFin3Equiv (X : Fin 3 → Type*) :
    CyclicTuple X ≃ (X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0) where
  toFun f := (f 0, f 1, f 2)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨f₀, f₁, f₂⟩; rfl

private lemma compFirst_eq_ite_of_two {X : Fin 3 → Type*} [∀ i, DecidableEq (X i)]
    (z₀ z₁ : X 2) (hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁)
    (f : CyclicTuple X) (x : X 0) :
    compFirst f x = if f 1 (f 0 x) = z₀ then f 2 z₀ else f 2 z₁ := by
  rw [compFirst_fin3]
  split_ifs with h
  · rw [h]
  · rcases hz_or (f 1 (f 0 x)) with h0 | h1
    · exact absurd h0 h
    · rw [h1]

private lemma stabilized_eq_pair_of_two {X : Fin 3 → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (z₀ z₁ : X 2) (hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁)
    (f : CyclicTuple X) {U₀ : Finset (X 0)} (hU₀ : U₀.card = 2) {m₀ : ℕ}
    (hm₀ : ∀ r ≥ m₀, Finset.univ.image ((compFirst f)^[r]) = U₀) :
    U₀ = {f 2 z₀, f 2 z₁} ∧ f 2 z₀ ≠ f 2 z₁ := by
  have hsub : U₀ ⊆ {f 2 z₀, f 2 z₁} := fun u hu ↦ by
    have hu' : u ∈ Finset.univ.image ((compFirst f)^[m₀ + 1]) :=
      (hm₀ (m₀ + 1) (Nat.le_succ m₀)).symm ▸ hu
    rcases Finset.mem_image.mp hu' with ⟨x, -, rfl⟩
    rw [Function.iterate_succ_apply', compFirst_eq_ite_of_two z₀ z₁ hz_or]
    split_ifs <;> simp
  have hUeq : U₀ = {f 2 z₀, f 2 z₁} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hU₀]; exact Finset.card_le_two)
  refine ⟨hUeq, fun heq ↦ ?_⟩
  have hc : ({f 2 z₀, f 2 z₁} : Finset (X 0)).card = 1 := by simp [heq]
  rw [← hUeq, hU₀] at hc; exact absurd hc (by decide)

private lemma pair_image_stabilizes_of_two {X : Fin 3 → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (z₀ z₁ : X 2) (hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁)
    (f : CyclicTuple X) (hsurj : compFirst f (f 2 z₀) ≠ compFirst f (f 2 z₁)) :
    ∀ r ≥ 1, Finset.univ.image ((compFirst f)^[r]) = {f 2 z₀, f 2 z₁} := by
  let U₀ : Finset (X 0) := {f 2 z₀, f 2 z₁}
  have hsub_univ : Finset.univ.image (compFirst f) ⊆ U₀ := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩
    rw [compFirst_eq_ite_of_two z₀ z₁ hz_or]
    split_ifs <;> simp [U₀]
  have hsub2 : {compFirst f (f 2 z₀), compFirst f (f 2 z₁)} ⊆ U₀.image (compFirst f) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    · rw [Finset.mem_singleton.mp hw]
      exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hUimg : U₀.image (compFirst f) = U₀ := Finset.eq_of_subset_of_card_le
    (Finset.Subset.trans (Finset.image_subset_image (Finset.subset_univ _)) hsub_univ) <| by
      have hcard2 := Finset.card_pair hsurj
      have hle : U₀.card ≤ 2 := Finset.card_le_two
      have hge := Finset.card_le_card hsub2; omega
  have himg1 : Finset.univ.image (compFirst f) = U₀ := Finset.Subset.antisymm hsub_univ
    (hUimg ▸ Finset.image_subset_image (Finset.subset_univ _))
  intro r hr; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction d with
  | zero => simpa using himg1
  | succ d ih => rw [Function.iterate_succ', ← Finset.image_image, ih (by omega), hUimg]

private lemma mem_lamOneOne_iff_of_two {X : Fin 3 → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (z₀ z₁ : X 2) (hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁)
    (f : CyclicTuple X) :
    f ∈ eventuallyLamCyclicSet X partitionOneOne ↔
      f 1 (f 0 (f 2 z₀)) = z₀ ∧ f 1 (f 0 (f 2 z₁)) ≠ z₀ := by
  classical
  rw [mem_eventuallyLamCyclicSet, isEventuallyLamCyclic_def]
  constructor
  · rintro ⟨U₀, hU₀, m₀, hm₀, σ, hσf, hσft⟩
    obtain ⟨hUeq, hfne⟩ := stabilized_eq_pair_of_two z₀ z₁ hz_or f hU₀ hm₀
    have hσ1 : σ = 1 := by
      rw [← Equiv.Perm.forall_mem_fullCycleType_eq_one_iff, hσft, partitionOneOne_parts]; simp
    have hfix : ∀ u ∈ U₀, compFirst f u = u := fun u hu ↦ by
      have h1 := hσf ⟨u, hu⟩; rw [hσ1, Equiv.Perm.one_apply] at h1; exact h1.symm
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hc := hfix _ (hUeq.symm ▸ Finset.mem_insert_self _ _)
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hc
      exact hfne hc.symm
    · intro heq
      have hc := hfix _ (hUeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_left_iff.mpr fun h ↦ absurd heq h] at hc
      exact hfne hc
  · rintro ⟨h0, h1⟩
    have hfne : f 2 z₀ ≠ f 2 z₁ := fun heq ↦ h1 (heq ▸ h0)
    have hfix0 : compFirst f (f 2 z₀) = f 2 z₀ := by
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    have hfix1 : compFirst f (f 2 z₁) = f 2 z₁ := by
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    refine ⟨{f 2 z₀, f 2 z₁}, Finset.card_pair hfne, 1,
      pair_image_stabilizes_of_two z₀ z₁ hz_or f (by rwa [hfix0, hfix1]), 1, fun u ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp u.2 with hu | hu
      · rw [Equiv.Perm.one_apply, hu, hfix0]
      · rw [Equiv.Perm.one_apply, Finset.mem_singleton.mp hu, hfix1]
    · rw [Equiv.Perm.fullCycleType_one, Fintype.card_coe, Finset.card_pair hfne,
        partitionOneOne_parts]
      decide

private lemma mem_lamTwo_iff_of_two {X : Fin 3 → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (z₀ z₁ : X 2) (hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁)
    (f : CyclicTuple X) :
    f ∈ eventuallyLamCyclicSet X (Nat.Partition.indiscrete 2) ↔
      f 1 (f 0 (f 2 z₁)) = z₀ ∧ f 1 (f 0 (f 2 z₀)) ≠ z₀ := by
  classical
  rw [mem_eventuallyLamCyclicSet, isEventuallyLamCyclic_def,
    Nat.Partition.indiscrete_parts (by decide)]
  constructor
  · rintro ⟨U₀, hU₀, m₀, hm₀, σ, hσf, hσft⟩
    obtain ⟨hUeq, -⟩ := stabilized_eq_pair_of_two z₀ z₁ hz_or f hU₀ hm₀
    have hsupp : σ.support = Finset.univ := by
      rw [← Equiv.Perm.fullCycleType_eq_cycleType_iff, hσft,
        ← Equiv.Perm.filter_fullCycleType_eq_cycleType, hσft]; decide
    have hmove : ∀ u ∈ U₀, compFirst f u ≠ u := fun u hu hfix ↦
      (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ _))
        (Subtype.ext ((hσf ⟨u, hu⟩).trans hfix))
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hc := hmove _ (hUeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hc
      exact hc rfl
    · intro heq
      have hc := hmove _ (hUeq.symm ▸ Finset.mem_insert_self _ _)
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_left_iff.mpr fun h ↦ absurd heq h] at hc
      exact hc rfl
  · rintro ⟨h1, h0⟩
    have hfne : f 2 z₀ ≠ f 2 z₁ := fun heq ↦ h0 (heq.symm ▸ h1)
    have hswap0 : compFirst f (f 2 z₀) = f 2 z₁ := by
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    have hswap1 : compFirst f (f 2 z₁) = f 2 z₀ := by
      rw [compFirst_eq_ite_of_two z₀ z₁ hz_or, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    let U₀ : Finset (X 0) := {f 2 z₀, f 2 z₁}
    let u₀ : U₀ := ⟨f 2 z₀, Finset.mem_insert_self _ _⟩
    let u₁ : U₀ := ⟨f 2 z₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    let σ : Equiv.Perm U₀ := Equiv.swap u₀ u₁
    have hsame : ∀ y : U₀, σ.SameCycle u₀ y := fun ⟨y, hy⟩ ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨0, rfl⟩
      · exact ⟨1, Subtype.ext (by simp [σ, u₀, u₁, Finset.mem_singleton.mp hy])⟩
    refine ⟨U₀, Finset.card_pair hfne, 1,
      pair_image_stabilizes_of_two z₀ z₁ hz_or f (by rwa [hswap0, hswap1, ne_comm]), σ,
      fun u ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp u.2 with hu | hu
      · rw [show u = u₀ from Subtype.ext hu, Equiv.swap_apply_left]; exact hswap0.symm
      · rw [show u = u₁ from Subtype.ext (Finset.mem_singleton.mp hu), Equiv.swap_apply_right]
        exact hswap1.symm
    · rw [Equiv.Perm.fullCycleType_of_forall_sameCycle σ hsame, Fintype.card_coe,
        Finset.card_pair hfne]

private noncomputable def fiberABEquiv {X : Fin 3 → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (z₀ z₁ u₀ u₁ : X 2) (hz01 : z₀ ≠ z₁)
    (hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁) (hu01 : u₀ ≠ u₁)
    (hu_or : ∀ z : X 2, z = u₀ ∨ z = u₁) (A : Finset (X 0)) (B : Finset (X 1)) :
    { p : (X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0) //
        Finset.univ.filter (fun y ↦ p.2.1 y = z₀) = B ∧
        Finset.univ.filter (fun x ↦ p.2.1 (p.1 x) = z₀) = A ∧
        p.2.2 u₀ ∈ A ∧ p.2.2 u₁ ∉ A } ≃
      (↥A → ↥B) × (↥(Finset.univ \ A) → ↥(Finset.univ \ B)) ×
        ↥A × ↥(Finset.univ \ A) where
  toFun p :=
    let hB : ∀ y, p.1.2.1 y = z₀ ↔ y ∈ B := fun y ↦ by simpa using congrArg (y ∈ ·) p.2.1
    let hA : ∀ x, p.1.1 x ∈ B ↔ x ∈ A := fun x ↦ by simpa [hB] using congrArg (x ∈ ·) p.2.2.1
    (fun x ↦ ⟨p.1.1 x.1, (hA x.1).mpr x.2⟩,
      fun x ↦ ⟨p.1.1 x.1, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, mt (hA x.1).mp (Finset.mem_sdiff.mp x.2).2⟩⟩,
      ⟨p.1.2.2 u₀, p.2.2.2.1⟩,
      ⟨p.1.2.2 u₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, p.2.2.2.2⟩⟩)
  invFun q :=
    ⟨(fun x ↦ if hx : x ∈ A then (q.1 ⟨x, hx⟩).1
        else (q.2.1 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1,
      fun y ↦ if y ∈ B then z₀ else z₁, fun z ↦ if z = u₀ then q.2.2.1.1 else q.2.2.2.1),
      by
        refine ⟨Finset.ext fun y ↦ ?_, Finset.ext fun x ↦ ?_, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hy <;> simp [hy, hz01.symm]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x ∈ A
          · simp [hx, (q.1 ⟨x, hx⟩).2]
          · have hnb : (q.2.1 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ B :=
              (Finset.mem_sdiff.mp
                (q.2.1 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
            simp [hx, hnb, hz01.symm]
        · simp [q.2.2.1.2]
        · simp [hu01.symm, (Finset.mem_sdiff.mp q.2.2.2.2).2]⟩
  left_inv p := Subtype.ext <| by
    have hB : ∀ y, p.1.2.1 y = z₀ ↔ y ∈ B := fun y ↦ by simpa using congrArg (y ∈ ·) p.2.1
    refine Prod.ext (funext fun x ↦ by dsimp; split_ifs <;> rfl)
      (Prod.ext (funext fun y ↦ by
        dsimp; split_ifs with hy
        · exact ((hB y).mpr hy).symm
        · rcases hz_or (p.1.2.1 y) with h0 | h1
          · exact absurd ((hB y).mp h0) hy
          · exact h1.symm)
        (funext fun z ↦ by rcases hu_or z with rfl | rfl <;> simp [hu01.symm]))
  right_inv q :=
    Prod.ext (funext fun x ↦ Subtype.ext (by dsimp; simp [x.2]))
      (Prod.ext (funext fun x ↦ Subtype.ext (by dsimp; simp [(Finset.mem_sdiff.mp x.2).2]))
        (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp [hu01.symm]))))

private lemma card_double_sum_of_pair {X : Fin 3 → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (z₀ z₁ u₀ u₁ : X 2) (hz01 : z₀ ≠ z₁)
    (hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁) (hu01 : u₀ ≠ u₁)
    (hu_or : ∀ z : X 2, z = u₀ ∨ z = u₁) :
    (Finset.univ.filter fun p : (X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0) ↦
      p.2.1 (p.1 (p.2.2 u₀)) = z₀ ∧ p.2.1 (p.1 (p.2.2 u₁)) ≠ z₀).card =
      ∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
        ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
          (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
            (a * b ^ a * ((Fintype.card (X 0) - a) *
              (Fintype.card (X 1) - b) ^ (Fintype.card (X 0) - a))) := by
  classical
  let Aof (p : (X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0)) : Finset (X 0) :=
    Finset.univ.filter fun x ↦ p.2.1 (p.1 x) = z₀
  let Bof (p : (X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0)) : Finset (X 1) :=
    Finset.univ.filter fun y ↦ p.2.1 y = z₀
  let S : Finset ((X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0)) :=
    Finset.univ.filter fun p ↦ p.2.1 (p.1 (p.2.2 u₀)) = z₀ ∧ p.2.1 (p.1 (p.2.2 u₁)) ≠ z₀
  let A_valid := Finset.univ.powerset.filter fun A : Finset (X 0) ↦
    1 ≤ A.card ∧ A.card ≤ Fintype.card (X 0) - 1
  let B_valid := Finset.univ.powerset.filter fun B : Finset (X 1) ↦
    1 ≤ B.card ∧ B.card ≤ Fintype.card (X 1) - 1
  have hmaps : ∀ p ∈ S, (Aof p, Bof p) ∈ A_valid ×ˢ B_valid := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hxA : p.2.2 u₀ ∈ Aof p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩
    have hA_le : (Aof p).card ≤ Fintype.card (X 0) - 1 := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ _)] using Finset.card_le_card
        (show Aof p ⊆ Finset.univ.erase (p.2.2 u₁) from fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hp.2 (h ▸ (Finset.mem_filter.mp hx).2), Finset.mem_univ _⟩)
    have hB_le : (Bof p).card ≤ Fintype.card (X 1) - 1 := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ _)] using Finset.card_le_card
        (show Bof p ⊆ Finset.univ.erase (p.1 (p.2.2 u₁)) from fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hp.2 (h ▸ (Finset.mem_filter.mp hy).2), Finset.mem_univ _⟩)
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pos.mpr ⟨_, hxA⟩, hA_le⟩,
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pos.mpr
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxA).2⟩⟩, hB_le⟩⟩
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ q ∈ A_valid ×ˢ B_valid,
      (S.filter (fun p ↦ (Aof p, Bof p) = q)).card =
        q.1.card * q.2.card ^ q.1.card * ((Fintype.card (X 0) - q.1.card) *
          (Fintype.card (X 1) - q.2.card) ^ (Fintype.card (X 0) - q.1.card)) := by
    rintro ⟨A, B⟩ _
    have heq : S.filter (fun p ↦ (Aof p, Bof p) = (A, B)) =
        Finset.univ.filter (fun p : (X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0) ↦
          Bof p = B ∧ Aof p = A ∧ p.2.2 u₀ ∈ A ∧ p.2.2 u₁ ∉ A) := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      have hmem (x : X 0) : x ∈ Aof p ↔ p.2.1 (p.1 x) = z₀ := by simp [Aof]
      exact ⟨fun ⟨hp, hA, hB⟩ ↦ ⟨hB, hA, hA ▸ (hmem _).mpr hp.1, fun hm ↦ hp.2 ((hmem _).mp
          (hA ▸ hm))⟩,
        fun ⟨hB, hA, h1, h2⟩ ↦ ⟨⟨(hmem _).mp (hA ▸ h1), fun h ↦ h2 (hA ▸ (hmem _).mpr h)⟩,
          hA, hB⟩⟩
    rw [heq, ← Fintype.card_subtype,
      Fintype.card_congr (fiberABEquiv z₀ z₁ u₀ u₁ hz01 hz_or hu01 hu_or A B),
      Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_univ]
    ring
  rw [Finset.sum_congr rfl hfib, Finset.sum_product]; dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.Icc 1 (Fintype.card (X 0) - 1))
      (fun A hA ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hA).2)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_Icc.mp ha
  have hfiltA : A_valid.filter (fun A ↦ A.card = a) =
      (Finset.univ : Finset (X 0)).powersetCard a := by
    ext A; simp only [A_valid, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.mem_powersetCard]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h ▸ ha'.1, h ▸ ha'.2⟩, h⟩⟩
  rw [hfiltA, Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2],
    Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.Icc 1 (Fintype.card (X 1) - 1))
      (fun B hB ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hB).2)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' := Finset.mem_Icc.mp hb
  have hfiltB : B_valid.filter (fun B ↦ B.card = b) =
      (Finset.univ : Finset (X 1)).powersetCard b := by
    ext B; simp only [B_valid, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.mem_powersetCard]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h ▸ hb'.1, h ▸ hb'.2⟩, h⟩⟩
  rw [hfiltB, Finset.sum_congr rfl fun B hB ↦ by
      rw [Finset.sum_congr rfl fun A _ ↦ by rw [(Finset.mem_powersetCard.mp hB).2],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  ring

private lemma card_lam_of_pair {X : Fin 3 → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (h2 : Fintype.card (X 2) = 2) (lam : Nat.Partition 2)
    (hl : ∀ z₀ z₁ : X 2, z₀ ≠ z₁ → (∀ z : X 2, z = z₀ ∨ z = z₁) → ∃ u₀ u₁ : X 2,
      u₀ ≠ u₁ ∧ (∀ z : X 2, z = u₀ ∨ z = u₁) ∧
      ∀ f : CyclicTuple X, f ∈ eventuallyLamCyclicSet X lam ↔
        f 1 (f 0 (f 2 u₀)) = z₀ ∧ f 1 (f 0 (f 2 u₁)) ≠ z₀) :
    (eventuallyLamCyclicSet X lam).card =
      ∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
        ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
          (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
            (a * b ^ a * ((Fintype.card (X 0) - a) *
              (Fintype.card (X 1) - b) ^ (Fintype.card (X 0) - a))) := by
  classical
  let e₂ := Fintype.equivFinOfCardEq h2
  let z₀ : X 2 := e₂.symm 0; let z₁ : X 2 := e₂.symm 1
  have hz01 : z₀ ≠ z₁ := fun h ↦ absurd (e₂.symm.injective h) (by decide)
  have hz_or : ∀ z : X 2, z = z₀ ∨ z = z₁ := fun z ↦ by
    rcases (by omega : e₂ z = 0 ∨ e₂ z = 1) with h | h
    · left; simpa [z₀] using congrArg e₂.symm h
    · right; simpa [z₁] using congrArg e₂.symm h
  obtain ⟨u₀, u₁, hu01, hu_or, hiff⟩ := hl z₀ z₁ hz01 hz_or
  have hbij : (eventuallyLamCyclicSet X lam).card =
      (Finset.univ.filter fun p : (X 0 → X 1) × (X 1 → X 2) × (X 2 → X 0) ↦
        p.2.1 (p.1 (p.2.2 u₀)) = z₀ ∧ p.2.1 (p.1 (p.2.2 u₁)) ≠ z₀).card :=
    Finset.card_bij (fun f _ ↦ cyclicTupleFin3Equiv X f)
      (fun f hf ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                     simpa [cyclicTupleFin3Equiv] using (hiff f).mp hf)
      (fun _ _ _ _ h ↦ (cyclicTupleFin3Equiv X).injective h)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(cyclicTupleFin3Equiv X).symm p, ?_, (cyclicTupleFin3Equiv X).apply_symm_apply p⟩
        rw [hiff]; simpa [cyclicTupleFin3Equiv] using hp)
  rw [hbij]
  exact card_double_sum_of_pair z₀ z₁ u₀ u₁ hz01 hz_or hu01 hu_or

/-- Combinatorial double-sum formula (`L1562–1563`) for the number of `(1, 1)`-cyclic triples
(two `3`-cycles) when `|X 2| = 2`. -/
theorem card_eventuallyLamCyclicSet_one_one (X : Fin 3 → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (h2 : Fintype.card (X 2) = 2) :
    (eventuallyLamCyclicSet X partitionOneOne).card =
      ∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
        ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
          (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
            (eventuallyConstantSet (fun i : Fin 3 ↦ Fin (![a, b, 1] i))).card *
            (eventuallyConstantSet (fun i : Fin 3 ↦
              Fin (![Fintype.card (X 0) - a, Fintype.card (X 1) - b, 1] i))).card := by
  rw [card_lam_of_pair h2 partitionOneOne fun z₀ z₁ h01 hz_or ↦
      ⟨z₀, z₁, h01, hz_or, mem_lamOneOne_iff_of_two z₀ z₁ hz_or⟩]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  rw [card_ec_a_b_1 ha'.1 hb'.1, card_ec_a_b_1 (by omega) (by omega)]
  ring

/-- Combinatorial double-sum formula (`L1564–1568`) for the number of `(2)`-cyclic triples
(one `6`-cycle) when `|X 2| = 2`. -/
theorem card_eventuallyLamCyclicSet_two (X : Fin 3 → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (h2 : Fintype.card (X 2) = 2) :
    (eventuallyLamCyclicSet X (Nat.Partition.indiscrete 2)).card =
      ∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
        ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
          (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
            (a * b ^ a * 1 * ((Fintype.card (X 0) - a) *
              (Fintype.card (X 1) - b) ^ (Fintype.card (X 0) - a) * 1)) := by
  rw [card_lam_of_pair h2 (Nat.Partition.indiscrete 2) fun z₀ z₁ h01 hz_or ↦
      ⟨z₁, z₀, h01.symm, fun z ↦ (hz_or z).symm, mem_lamTwo_iff_of_two z₀ z₁ hz_or⟩]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma card_univ_eq_ec_add_two_three_cycles (X : Fin 3 → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (hm : 1 ≤ Fintype.card (X 0)) (hn : 1 ≤ Fintype.card (X 1))
    (h2 : Fintype.card (X 2) = 2) :
    (Finset.univ : Finset (CyclicTuple X)).card =
      (eventuallyConstantSet X).card +
        (eventuallyLamCyclicSet X partitionOneOne).card +
        (eventuallyLamCyclicSet X (Nat.Partition.indiscrete 2)).card := by
  have hne : ∀ i : Fin 3, Nonempty (X i) := fun i ↦ by
    fin_cases i <;> exact Fintype.card_pos_iff.mp (by dsimp; omega)
  have huniv :
      (Finset.univ : Finset (CyclicTuple X)) =
        eventuallyConstantSet X ∪
          eventuallyLamCyclicSet X partitionOneOne ∪
          eventuallyLamCyclicSet X (Nat.Partition.indiscrete 2) := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    obtain ⟨N, hNpos, lam, hlam⟩ := exists_isEventuallyLamCyclic f
    obtain ⟨U, hUN, -, -⟩ := (isEventuallyLamCyclic_iff_cyclicPart lam f).mp hlam
    have hNle : N ≤ 2 := by
      have hc := (isNChoiceSet_def N U).mp ((mem_nChoiceSets N U).mp hUN) 2
      have hle : (compSlice U 2).card ≤ Fintype.card (X 2) := Finset.card_le_univ _
      omega
    rcases (by omega : N = 1 ∨ N = 2) with rfl | rfl
    · left; left
      rw [eventuallyConstantSet_eq_one, eventuallyNCyclicSet_eq_lam X Nat.one_pos,
        mem_eventuallyLamCyclicSet]
      rwa [Nat.Partition.UniquePartitionOne.uniq lam] at hlam
    · rcases partition_two_eq lam with rfl | rfl
      · left; right; exact (mem_eventuallyLamCyclicSet _ f).mpr hlam
      · right; exact (mem_eventuallyLamCyclicSet _ f).mpr hlam
  have hdisj {N₁ N₂ : ℕ} {l₁ : Nat.Partition N₁} {l₂ : Nat.Partition N₂}
      (hne : l₁.parts ≠ l₂.parts) :
      Disjoint (eventuallyLamCyclicSet X l₁) (eventuallyLamCyclicSet X l₂) :=
    Finset.disjoint_left.mpr fun f h₁ h₂ ↦ hne (isEventuallyLamCyclic_unique
      ((mem_eventuallyLamCyclicSet _ f).mp h₁) ((mem_eventuallyLamCyclicSet _ f).mp h₂))
  have hd12 : Disjoint (eventuallyConstantSet X) (eventuallyLamCyclicSet X partitionOneOne) := by
    rw [eventuallyConstantSet_eq_one, eventuallyNCyclicSet_eq_lam X Nat.one_pos]
    exact hdisj (by
      rw [Nat.Partition.indiscrete_parts one_ne_zero, partitionOneOne_parts]; decide)
  have hd13 : Disjoint (eventuallyConstantSet X)
      (eventuallyLamCyclicSet X (Nat.Partition.indiscrete 2)) := by
    rw [eventuallyConstantSet_eq_one, eventuallyNCyclicSet_eq_lam X Nat.one_pos]
    exact hdisj (by
      rw [Nat.Partition.indiscrete_parts one_ne_zero, Nat.Partition.indiscrete_parts (by decide)]
      decide)
  have hd23 := hdisj (l₁ := partitionOneOne) (l₂ := Nat.Partition.indiscrete 2)
    (by rw [partitionOneOne_parts, Nat.Partition.indiscrete_parts (by decide)]; decide)
  rw [huniv, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12]

/-- Additive partition identity (`L1553–1560`) relating `|(m, n, 2)|`, the two-`3`-cycle sum,
and the `6`-cycle sum to the total number `2^n n^m m^2` of cyclic triples. -/
theorem card_ec_m_n_2_add (X : Fin 3 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hm : 1 ≤ Fintype.card (X 0)) (hn : 1 ≤ Fintype.card (X 1))
    (h2 : Fintype.card (X 2) = 2) :
    (eventuallyConstantSet X).card +
        (∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
          ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
            (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
              (eventuallyConstantSet (fun i : Fin 3 ↦ Fin (![a, b, 1] i))).card *
              (eventuallyConstantSet (fun i : Fin 3 ↦
                Fin (![Fintype.card (X 0) - a, Fintype.card (X 1) - b, 1] i))).card) +
        (∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
          ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
            (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
              (a * b ^ a * 1 * ((Fintype.card (X 0) - a) *
                (Fintype.card (X 1) - b) ^ (Fintype.card (X 0) - a) * 1))) =
      2 ^ Fintype.card (X 1) * Fintype.card (X 1) ^ Fintype.card (X 0) *
        Fintype.card (X 0) ^ 2 := by
  have htot : (Finset.univ : Finset (CyclicTuple X)).card =
      2 ^ Fintype.card (X 1) * Fintype.card (X 1) ^ Fintype.card (X 0) *
        Fintype.card (X 0) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_pi, Fin.prod_univ_three]
    simp only [Fintype.card_fun, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, h2]
    ring
  rw [← htot, card_univ_eq_ec_add_two_three_cycles X hm hn h2,
    card_eventuallyLamCyclicSet_one_one X h2, card_eventuallyLamCyclicSet_two X h2]

/-- **Example `prop_m_n_2` (`L1553–1560`)**: natural-number cardinality formula for eventually
constant triples on sets of sizes `(m, n, 2)` via partition into eventually constant triples,
two `3`-cycles, and one `6`-cycle. -/
theorem card_ec_m_n_2 (X : Fin 3 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hm : 1 ≤ Fintype.card (X 0)) (hn : 1 ≤ Fintype.card (X 1))
    (h2 : Fintype.card (X 2) = 2) :
    (eventuallyConstantSet X).card =
      2 ^ Fintype.card (X 1) * Fintype.card (X 1) ^ Fintype.card (X 0) *
          Fintype.card (X 0) ^ 2 -
        (∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
          ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
            (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
              (eventuallyConstantSet (fun i : Fin 3 ↦ Fin (![a, b, 1] i))).card *
              (eventuallyConstantSet (fun i : Fin 3 ↦
                Fin (![Fintype.card (X 0) - a, Fintype.card (X 1) - b, 1] i))).card) -
        (∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
          ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
            (Fintype.card (X 0)).choose a * (Fintype.card (X 1)).choose b *
              (a * b ^ a * 1 * ((Fintype.card (X 0) - a) *
                (Fintype.card (X 1) - b) ^ (Fintype.card (X 0) - a) * 1))) := by
  have hadd := card_ec_m_n_2_add X hm hn h2; omega

/-- Integer cardinality formula (`L1553–1560`) for eventually constant triples on sets of sizes
`(m, n, 2)`. -/
theorem card_ec_m_n_2_int (X : Fin 3 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hm : 1 ≤ Fintype.card (X 0)) (hn : 1 ≤ Fintype.card (X 1))
    (h2 : Fintype.card (X 2) = 2) :
    ((eventuallyConstantSet X).card : ℤ) =
      (2 : ℤ) ^ Fintype.card (X 1) * (Fintype.card (X 1) : ℤ) ^ Fintype.card (X 0) *
          (Fintype.card (X 0) : ℤ) ^ 2 -
        (∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
          ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
            ((Fintype.card (X 0)).choose a : ℤ) * ((Fintype.card (X 1)).choose b : ℤ) *
              ((eventuallyConstantSet (fun i : Fin 3 ↦ Fin (![a, b, 1] i))).card : ℤ) *
              ((eventuallyConstantSet (fun i : Fin 3 ↦
                Fin (![Fintype.card (X 0) - a, Fintype.card (X 1) - b, 1] i))).card : ℤ)) -
        (∑ a ∈ Finset.Icc 1 (Fintype.card (X 0) - 1),
          ∑ b ∈ Finset.Icc 1 (Fintype.card (X 1) - 1),
            ((Fintype.card (X 0)).choose a : ℤ) * ((Fintype.card (X 1)).choose b : ℤ) *
              ((a : ℤ) * (b : ℤ) ^ a * 1 *
                (((Fintype.card (X 0) - a : ℕ) : ℤ) *
                  ((Fintype.card (X 1) - b : ℕ) : ℤ) ^ (Fintype.card (X 0) - a) * 1))) := by
  have hz := congrArg (Nat.cast (R := ℤ)) (card_ec_m_n_2_add X hm hn h2)
  push_cast at hz; linarith

private lemma fin2_or (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp

/-- Component family `X₀ = Fin 5`, `X₁ = Fin 4`, `X₂ = Fin 2` for the left half of `fig_00008`. -/
abbrev fig00008LeftX (i : Fin 3) : Type := Fin (![5, 4, 2] i)

/-- Explicit cyclic triple `(f, g, h)` from the left half of `fig_00008`:
`f = (0↦1, 1↦0, 2↦1, 3↦2, 4↦3)`, `g = (0↦1, 1↦0, 2↦1, 3↦0)`, `h = (0↦2, 1↦3)`. -/
def fig00008LeftTuple : CyclicTuple fig00008LeftX
  | ⟨0, _⟩ => (![1, 0, 1, 2, 3] : Fin 5 → Fin 4)
  | ⟨1, _⟩ => (![1, 0, 1, 0] : Fin 4 → Fin 2)
  | ⟨2, _⟩ => (![2, 3] : Fin 2 → Fin 5)

/-- Definitional component maps of `fig00008LeftTuple`. -/
theorem fig00008LeftTuple_def :
    fig00008LeftTuple 0 = (![1, 0, 1, 2, 3] : Fin 5 → Fin 4) ∧
      fig00008LeftTuple 1 = (![1, 0, 1, 0] : Fin 4 → Fin 2) ∧
      fig00008LeftTuple 2 = (![2, 3] : Fin 2 → Fin 5) := by exact ⟨rfl, rfl, rfl⟩

/-- Concrete witness from the left half of `fig_00008` (`m = 5`, `n = 4`): two `3`-cycles
belonging to `eventuallyLamCyclicSet fig00008LeftX partitionOneOne`. -/
theorem fig00008_left_witness :
    fig00008LeftTuple ∈ eventuallyLamCyclicSet fig00008LeftX partitionOneOne ∧
      Fintype.card (fig00008LeftX 0) = 5 ∧ Fintype.card (fig00008LeftX 1) = 4 ∧
      Fintype.card (fig00008LeftX 2) = 2 := by
  refine ⟨?_, Fintype.card_fin 5, Fintype.card_fin 4, Fintype.card_fin 2⟩
  rw [mem_lamOneOne_iff_of_two (X := fig00008LeftX) (0 : Fin 2) (1 : Fin 2) fin2_or]
  have h0 : (![1, 0, 1, 0] : Fin 4 → Fin 2)
      ((![1, 0, 1, 2, 3] : Fin 5 → Fin 4) ((![2, 3] : Fin 2 → Fin 5) 0)) = (0 : Fin 2) := by
    decide
  have h1 : (![1, 0, 1, 0] : Fin 4 → Fin 2)
      ((![1, 0, 1, 2, 3] : Fin 5 → Fin 4) ((![2, 3] : Fin 2 → Fin 5) 1)) ≠ (0 : Fin 2) := by
    decide
  rw [fig00008LeftTuple_def.1, fig00008LeftTuple_def.2.1, fig00008LeftTuple_def.2.2]
  exact ⟨h0, h1⟩

/-- Component family `X₀ = Fin 5`, `X₁ = Fin 5`, `X₂ = Fin 2` for the right half of
`fig_00008`. -/
abbrev fig00008RightX (i : Fin 3) : Type := Fin (![5, 5, 2] i)

/-- Explicit cyclic triple `(f, g, h)` from the right half of `fig_00008`:
`f = (0↦1, 1↦0, 2↦1, 3↦3, 4↦4)`, `g = (0↦1, 1↦0, 2↦1, 3↦0, 4↦1)`, `h = (0↦1, 1↦3)`. -/
def fig00008RightTuple : CyclicTuple fig00008RightX
  | ⟨0, _⟩ => (![1, 0, 1, 3, 4] : Fin 5 → Fin 5)
  | ⟨1, _⟩ => (![1, 0, 1, 0, 1] : Fin 5 → Fin 2)
  | ⟨2, _⟩ => (![1, 3] : Fin 2 → Fin 5)

/-- Definitional component maps of `fig00008RightTuple`. -/
theorem fig00008RightTuple_def :
    fig00008RightTuple 0 = (![1, 0, 1, 3, 4] : Fin 5 → Fin 5) ∧
      fig00008RightTuple 1 = (![1, 0, 1, 0, 1] : Fin 5 → Fin 2) ∧
      fig00008RightTuple 2 = (![1, 3] : Fin 2 → Fin 5) := by exact ⟨rfl, rfl, rfl⟩

/-- Concrete witness from the right half of `fig_00008` (`m = 5`, `n = 5`): one `6`-cycle
belonging to `eventuallyLamCyclicSet fig00008RightX (Nat.Partition.indiscrete 2)`. -/
theorem fig00008_right_witness :
    fig00008RightTuple ∈ eventuallyLamCyclicSet fig00008RightX (Nat.Partition.indiscrete 2) ∧
      Fintype.card (fig00008RightX 0) = 5 ∧ Fintype.card (fig00008RightX 1) = 5 ∧
      Fintype.card (fig00008RightX 2) = 2 := by
  refine ⟨?_, Fintype.card_fin 5, Fintype.card_fin 5, Fintype.card_fin 2⟩
  rw [mem_lamTwo_iff_of_two (X := fig00008RightX) (0 : Fin 2) (1 : Fin 2) fin2_or]
  have h1 : (![1, 0, 1, 0, 1] : Fin 5 → Fin 2)
      ((![1, 0, 1, 3, 4] : Fin 5 → Fin 5) ((![1, 3] : Fin 2 → Fin 5) 1)) = (0 : Fin 2) := by
    decide
  have h0 : (![1, 0, 1, 0, 1] : Fin 5 → Fin 2)
      ((![1, 0, 1, 3, 4] : Fin 5 → Fin 5) ((![1, 3] : Fin 2 → Fin 5) 0)) ≠ (0 : Fin 2) := by
    decide
  rw [fig00008RightTuple_def.1, fig00008RightTuple_def.2.1, fig00008RightTuple_def.2.2]
  exact ⟨h1, h0⟩

end EventuallyLamCyclicTriples

end Papers.arxiv_2604_16255
