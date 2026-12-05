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

public import Papers.arxiv_2610_07214.ComputationTables
public import Papers.arxiv_2610_07214.ComputationFailForms
public import Mathlib.Data.Set.Card

import Papers.arxiv_2610_07214.ComputationBatch0
import Papers.arxiv_2610_07214.ComputationBatch1
import Papers.arxiv_2610_07214.ComputationBatch2
import Papers.arxiv_2610_07214.ComputationBatch3
import Papers.arxiv_2610_07214.ComputationBatch4
import Papers.arxiv_2610_07214.ComputationBatch5
import Mathlib.Tactic.FinCases

/-!
# Computational Verification Up to $10^8$ for Primes $p \equiv 7 \pmod{36}$

This module assembles the batched segmented sieve verification (`ComputationBatch0`–`5`),
linear-form soundness (`ComputationFailForms`), and the verified complete-failure table
(`ComputationTables`) to establish the computational verification up to $10^8$ for primes
$p \equiv 7 \pmod{36}$ (`arXiv:2610.07214`).

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms, zero `native_decide`).

## Main declarations

- `exists_le_three_squarefree_sub_of_lt_10Pow8`
- `exists_mem_zero_one_two_three_five_squarefree_sub_of_lt_10Pow8`
- `isOnePowerSquarefree_of_prime_modEq_36_lt_10Pow8`
- `lt_10Pow8_and_isCompleteFailure_iff`
- `setOf_lt_10Pow8_and_isCompleteFailure_eq`
- `ncard_setOf_lt_10Pow8_and_isCompleteFailure`
- `thirtyTwo_lt_and_squarefree_sub_thirtyTwo_of_mem_completeFailuresBelow10Pow8`
- `computational_verification_10Pow8`

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 5:
  - `\label{thm:computational}`: `computational_verification_10Pow8` and its companion
    corollaries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07214

open ComputationSieve

private theorem checkSeg_forall (i : Fin 24) : checkSeg i.1 = true := by
  have hmem : i.1 % 4 ∈ List.range 4 := List.mem_range.mpr (Nat.mod_lt i.1 (by decide))
  rw [← Nat.div_add_mod i.1 4]
  obtain ⟨q, hq⟩ : ∃ q : Fin 6, q.1 = i.1 / 4 := ⟨⟨i.1 / 4, by omega⟩, rfl⟩
  rw [← hq]
  fin_cases q
  · exact List.all_eq_true.mp checkSeg_batch0 _ hmem
  · exact List.all_eq_true.mp checkSeg_batch1 _ hmem
  · exact List.all_eq_true.mp checkSeg_batch2 _ hmem
  · exact List.all_eq_true.mp checkSeg_batch3 _ hmem
  · exact List.all_eq_true.mp checkSeg_batch4 _ hmem
  · exact List.all_eq_true.mp checkSeg_batch5 _ hmem

/-- Every prime `p < 10 ^ 8` with `p ≡ 7 [MOD 36]` that is not one of the eleven complete
failures below `10 ^ 8` satisfies `Squarefree (p - 2 ^ a)` for some `a ≤ 3` with `2 ^ a < p`. -/
theorem exists_le_three_squarefree_sub_of_lt_10Pow8 {p : ℕ}
    (hp_prime : p.Prime) (hp36 : p ≡ 7 [MOD 36]) (hp_lt : p < 10 ^ 8)
    (hnot_exc : p ∉ completeFailuresBelow10Pow8) :
    ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a) := by
  obtain ⟨k, rfl⟩ := nat_modEq_36_iff_exists.mp hp36
  have hk_lim : k < limitK := by rw [limitK_def]; omega
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨1, by decide, by decide, ?_⟩
    rw [show 36 * 0 + 7 - 2 ^ 1 = 5 by decide]
    exact (by decide : Nat.Prime 5).squarefree
  · have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set segIdx := k / segLen; set j := k % segLen
    have hj : j < segLen := Nat.mod_lt k (by rw [segLen_def]; decide)
    have hseg_lt : segIdx < 24 :=
      Nat.div_lt_of_lt_mul (by rw [limitK_def, segLen_def] at *; omega)
    have hk_eq : segIdx * segLen + j = k := by
      have hdm := Nat.div_add_mod k segLen; rw [Nat.mul_comm] at hdm; exact hdm
    have hcheck : checkSeg segIdx = true := checkSeg_forall ⟨segIdx, hseg_lt⟩
    rw [← hk_eq] at hpos hk_lim hp_prime hnot_exc ⊢
    exact checkSeg_sound hcheck hj hk_lim hpos hp_prime hnot_exc

/-- Every prime `p < 10 ^ 8` with `p ≡ 7 [MOD 36]` can be written as `p = 2 ^ a + m` with
`a ∈ ({0, 1, 2, 3, 5} : Finset ℕ)` and `m` squarefree. -/
theorem exists_mem_zero_one_two_three_five_squarefree_sub_of_lt_10Pow8 {p : ℕ}
    (hp_prime : p.Prime) (hp36 : p ≡ 7 [MOD 36]) (hp_lt : p < 10 ^ 8) :
    ∃ a ∈ ({0, 1, 2, 3, 5} : Finset ℕ), 2 ^ a < p ∧ Squarefree (p - 2 ^ a) := by
  by_cases hexc : p ∈ completeFailuresBelow10Pow8
  · obtain ⟨_, x, q₁, q₂, q₃, q₄, hrow⟩ := mem_completeFailuresBelow10Pow8_exists_row hexc
    rw [isTable2FailureRow_iff] at hrow
    exact ⟨5, by decide, by omega, by simpa using hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · obtain ⟨a, ha3, hpow, hsq⟩ :=
      exists_le_three_squarefree_sub_of_lt_10Pow8 hp_prime hp36 hp_lt hexc
    refine ⟨a, ?_, hpow, hsq⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k.1 = a := ⟨⟨a, by omega⟩, rfl⟩
    rw [← hk]; fin_cases k <;> decide

/-- Every prime `p < 10 ^ 8` with `p ≡ 7 [MOD 36]` is one-power squarefree. -/
theorem isOnePowerSquarefree_of_prime_modEq_36_lt_10Pow8 {p : ℕ}
    (hp_prime : p.Prime) (hp36 : p ≡ 7 [MOD 36]) (hp_lt : p < 10 ^ 8) :
    Nat.IsOnePowerSquarefree p := by
  obtain ⟨a, _, hpow, hsq⟩ :=
    exists_mem_zero_one_two_three_five_squarefree_sub_of_lt_10Pow8 hp_prime hp36 hp_lt
  exact Nat.isOnePowerSquarefree_of_squarefree_sub hpow hsq

/-- A natural number `p < 10 ^ 8` is a complete failure if and only if it belongs to
`completeFailuresBelow10Pow8`. -/
theorem lt_10Pow8_and_isCompleteFailure_iff {p : ℕ} :
    (p < 10 ^ 8 ∧ IsCompleteFailure p) ↔ p ∈ completeFailuresBelow10Pow8 := by
  constructor
  · rintro ⟨hp_lt, hfail⟩
    by_contra hnot_exc
    obtain ⟨a, ha3, hpow, hsq⟩ :=
      exists_le_three_squarefree_sub_of_lt_10Pow8 hfail.1 hfail.2.1 hp_lt hnot_exc
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k.1 = a := ⟨⟨a, by omega⟩, rfl⟩
    rw [← hk] at hsq
    fin_cases k
    · exact hfail.2.2.1 (by simpa using hsq)
    · exact hfail.2.2.2.1 (by simpa using hsq)
    · exact hfail.2.2.2.2.1 (by simpa using hsq)
    · exact hfail.2.2.2.2.2 (by simpa using hsq)
  · intro hp_mem
    obtain ⟨hp_lt, x, q₁, q₂, q₃, q₄, hrow⟩ := mem_completeFailuresBelow10Pow8_exists_row hp_mem
    rw [isTable2FailureRow_iff] at hrow
    exact ⟨hp_lt, hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The set of complete failures below `10 ^ 8` equals `completeFailuresBelow10Pow8`. -/
theorem setOf_lt_10Pow8_and_isCompleteFailure_eq :
    {p : ℕ | p < 10 ^ 8 ∧ IsCompleteFailure p} = (completeFailuresBelow10Pow8 : Set ℕ) := by
  ext p; exact lt_10Pow8_and_isCompleteFailure_iff

/-- There are exactly eleven complete failures below `10 ^ 8`. -/
theorem ncard_setOf_lt_10Pow8_and_isCompleteFailure :
    {p : ℕ | p < 10 ^ 8 ∧ IsCompleteFailure p}.ncard = 11 := by
  rw [setOf_lt_10Pow8_and_isCompleteFailure_eq, Set.ncard_coe_finset,
    card_completeFailuresBelow10Pow8]

/-- Every complete failure `p` below `10 ^ 8` satisfies `32 < p`, `Squarefree (p - 32)`, and
`¬ Squarefree (p - 16)`. -/
theorem thirtyTwo_lt_and_squarefree_sub_thirtyTwo_of_mem_completeFailuresBelow10Pow8 {p : ℕ}
    (hp : p ∈ completeFailuresBelow10Pow8) :
    32 < p ∧ Squarefree (p - 32) ∧ ¬ Squarefree (p - 16) := by
  obtain ⟨_, x, q₁, q₂, q₃, q₄, hrow⟩ := mem_completeFailuresBelow10Pow8_exists_row hp
  have h16 := hrow.not_squarefree_sub_sixteen
  rw [isTable2FailureRow_iff] at hrow
  exact ⟨hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h16⟩

/-- Computational verification for primes `p ≡ 7 [MOD 36]` below `10 ^ 8`:
every such prime can be written as `p = 2 ^ a + m` with `a ∈ {0, 1, 2, 3, 5}` and `m`
squarefree (in particular, `Nat.IsOnePowerSquarefree p`), the set of complete failures below
`10 ^ 8` is precisely `completeFailuresBelow10Pow8` of cardinality `11`, and each of the
eleven complete failures satisfies `32 < p`, `Squarefree (p - 32)`, and
`¬ Squarefree (p - 16)`. -/
theorem computational_verification_10Pow8 :
    (∀ {p : ℕ}, p.Prime → p ≡ 7 [MOD 36] → p < 10 ^ 8 →
      ∃ a ∈ ({0, 1, 2, 3, 5} : Finset ℕ), 2 ^ a < p ∧ Squarefree (p - 2 ^ a)) ∧
    (∀ {p : ℕ}, p.Prime → p ≡ 7 [MOD 36] → p < 10 ^ 8 → Nat.IsOnePowerSquarefree p) ∧
    ({p : ℕ | p < 10 ^ 8 ∧ IsCompleteFailure p} = (completeFailuresBelow10Pow8 : Set ℕ)) ∧
    (completeFailuresBelow10Pow8.card = 11) ∧
    (∀ p ∈ completeFailuresBelow10Pow8, 32 < p ∧ Squarefree (p - 32) ∧ ¬ Squarefree (p - 16)) :=
  ⟨fun hp hp36 hlt ↦ exists_mem_zero_one_two_three_five_squarefree_sub_of_lt_10Pow8 hp hp36 hlt,
   fun hp hp36 hlt ↦ isOnePowerSquarefree_of_prime_modEq_36_lt_10Pow8 hp hp36 hlt,
   setOf_lt_10Pow8_and_isCompleteFailure_eq, card_completeFailuresBelow10Pow8,
   fun _ hp ↦ thirtyTwo_lt_and_squarefree_sub_thirtyTwo_of_mem_completeFailuresBelow10Pow8 hp⟩

end Papers.arxiv_2610_07214
