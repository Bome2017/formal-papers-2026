module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of
   $\mathbb{Z}$ Has lcm Exceeding 10000", arXiv:2607.25628 (v1),
   https://arxiv.org/abs/2607.25628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25628.CapacityInstances

/-!
# Candidate Enumeration to `10000` and the Headline Odd-Covering Exclusion

This module formalizes the strict intermediate rung at `945` (Section 4.4), Step 5 (Section 4.5:
completeness of the 23-element odd abundant candidate list up to `10000` via the structural
scanner `enumOk`), and Section 4.6 (composition yielding the headline exclusion
`odd_covering_lcm_gt_10000`) of Mian and Siddique (`arXiv:2607.25628v1`) under standard Lean
axioms.

Combining the abundancy floor `odd_covering_lcm_ge_945` with the capacity exclusion
`no_covering_lcm_dvd_945` first gives the strict inequality `odd_covering_lcm_gt_945`. Next, the
Boolean scanner `enumOk` tests each positive integer up to `10000` by short-circuiting on parity,
membership in `oddAbundantBelow10000`, and deficiency via the constant-fuel paired-divisor
evaluator `sigma100`. Proving scanner soundness (`enumOk_sound`) and discharging
`enum_ok_10000 : enumOk 10000 = true` in kernel-checked range blocks establishes
`odd_abundant_le_10000_mem`, characterizes all odd non-deficient integers `≤ 10000`
(`odd_nondeficient_le_10000_iff`), confirms that no odd integer `≤ 10000` is perfect
(`not_perfect_of_odd_le_10000`), and composes Steps 1–5 into `odd_covering_lcm_gt_10000` and
`not_isCoveringNumber_of_odd_le_10000`.

## Main declarations

- `Papers.arxiv_2607_25628.odd_covering_lcm_gt_945`,
  `Papers.arxiv_2607_25628.odd_coversInt_lcm_gt_945`,
  `Papers.arxiv_2607_25628.not_isCoveringNumber_of_odd_le_945`: strict intermediate lcm bound
  above `945`.
- `Papers.arxiv_2607_25628.enumOk`, `Papers.arxiv_2607_25628.enumOk_sound`,
  `Papers.arxiv_2607_25628.enum_ok_10000`: Step 5 structural scanner, inductive soundness, and
  kernel-checked `10000` scan.
- `Papers.arxiv_2607_25628.odd_abundant_le_10000_mem`,
  `Papers.arxiv_2607_25628.odd_nondeficient_le_10000_iff`,
  `Papers.arxiv_2607_25628.odd_abundant_le_10000_iff`,
  `Papers.arxiv_2607_25628.not_perfect_of_odd_le_10000`: completeness of `oddAbundantBelow10000`
  among odd non-deficient integers `≤ 10000` and absence of odd perfect numbers `≤ 10000`.
- `Papers.arxiv_2607_25628.odd_covering_lcm_gt_10000`,
  `Papers.arxiv_2607_25628.odd_coversInt_lcm_gt_10000`,
  `Papers.arxiv_2607_25628.not_isCoveringNumber_of_odd_le_10000`,
  `Papers.arxiv_2607_25628.not_coversRange_of_odd_le_10000`: headline `10000 < lcm` exclusion
  for odd coverings of `ℤ` with distinct moduli `> 1`.

## Source correspondence

From `erdos7-odd-covering.tex` (`arXiv:2607.25628v1`):
- Section 1 (lines 181–186, 215–217) & Section 4.4 (`\label{sec:capacity}`, lines 436–438):
  `odd_covering_lcm_gt_945`, `odd_coversInt_lcm_gt_945`, `not_isCoveringNumber_of_odd_le_945`.
- Section 4.5 (`\label{sec:enumeration}`, lines 451–501) & Appendix A (line 718): `enumOk`,
  `enumOk_sound`, `enum_ok_10000`, `odd_abundant_le_10000_mem`, `odd_nondeficient_le_10000_iff`,
  `odd_abundant_le_10000_iff`, `not_perfect_of_odd_le_10000`.
- Section 1 (lines 181–186), Section 2.2 (lines 269–279), & Section 4.6
  (`\label{sec:composition}`, lines 502–509): `odd_covering_lcm_gt_10000`,
  `odd_coversInt_lcm_gt_10000`, `not_isCoveringNumber_of_odd_le_10000`,
  `not_coversRange_of_odd_le_10000`, `exists_covering_lcm_le_10000`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25628

open scoped BigOperators

section IntermediateRung945

/-- Any covering of `ℤ` by finitely many congruence classes with pairwise distinct odd moduli
strictly greater than `1` has least common multiple strictly exceeding `945`. -/
theorem odd_covering_lcm_gt_945
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i))
    (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ (x - a i)) :
    945 < Finset.univ.lcm n := by
  have hge : 945 ≤ Finset.univ.lcm n := odd_covering_lcm_ge_945 n a hgt hodd hinj hcov
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  exact no_covering_lcm_dvd_945 n a hgt hinj (coversInt_iff.mpr hcov) (heq ▸ dvd_rfl)

/-- `CoversInt` phrasing of `odd_covering_lcm_gt_945`. -/
theorem odd_coversInt_lcm_gt_945
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i))
    (hinj : Function.Injective n) (hcov : CoversInt n a) :
    945 < Finset.univ.lcm n :=
  odd_covering_lcm_gt_945 n a hgt hodd hinj (coversInt_iff.mp hcov)

/-- No odd natural number `N ≤ 945` is a covering number. -/
theorem not_isCoveringNumber_of_odd_le_945 {N : ℕ} (hodd : Odd N) (hle : N ≤ 945) :
    ¬ IsCoveringNumber N := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact not_isCoveringNumber_of_odd_lt_945 hlt hodd
  · exact not_isCoveringNumber_945

end IntermediateRung945

section ScannerAndEnumeration

/-- Structural Boolean scanner verifying that every positive integer `L ≤ M` is either even, a
member of `oddAbundantBelow10000`, or deficient according to `sigma100 L < 2 * L`. -/
@[expose]
def enumOk : ℕ → Bool
  | 0 => true
  | L + 1 =>
      (decide ((L + 1) % 2 = 0)
        || decide ((L + 1) ∈ oddAbundantBelow10000)
        || decide (sigma100 (L + 1) < 2 * (L + 1)))
      && enumOk L

@[simp]
theorem enumOk_zero : enumOk 0 = true := rfl

theorem enumOk_succ (L : ℕ) :
    enumOk (L + 1) =
      ((decide ((L + 1) % 2 = 0)
          || decide ((L + 1) ∈ oddAbundantBelow10000)
          || decide (sigma100 (L + 1) < 2 * (L + 1)))
        && enumOk L) := rfl

/-- Soundness of `enumOk`: if `enumOk M = true`, then every odd `L ≤ M` with `2 * L ≤ sigma100 L`
belongs to `oddAbundantBelow10000`. -/
theorem enumOk_sound {M : ℕ} (hok : enumOk M = true) :
    ∀ L ≤ M, Odd L → 2 * L ≤ sigma100 L → L ∈ oddAbundantBelow10000 := by
  induction M with
  | zero =>
      intro L hle hodd _
      rcases hodd with ⟨k, hk⟩
      omega
  | succ m ih =>
      rw [enumOk_succ, Bool.and_eq_true] at hok
      rcases hok with ⟨hstep, hm⟩
      intro L hle hodd hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
        rcases hstep with (heven | hmem) | hlt_sig
        · have hmod : (m + 1) % 2 = 1 := Nat.odd_iff.mp hodd
          omega
        · exact hmem
        · omega
      · exact ih hm L (Nat.lt_succ_iff.mp hlt) hodd hge

private def enumRangeOk (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      (decide ((lo + k + 1) % 2 = 0)
        || decide ((lo + k + 1) ∈ oddAbundantBelow10000)
        || decide (sigma100 (lo + k + 1) < 2 * (lo + k + 1)))
      && enumRangeOk lo k

private lemma enumOk_add_eq (lo k : ℕ) :
    enumOk (lo + k) = (enumRangeOk lo k && enumOk lo) := by
  induction k with
  | zero => simp [enumRangeOk]
  | succ k ih =>
      rw [← Nat.add_assoc, enumOk_succ, ih, enumRangeOk, Bool.and_assoc]

private lemma enumOk_step {lo k n : ℕ} (hlo : enumOk lo = true)
    (hrange : enumRangeOk lo k = true) (heq : lo + k = n) :
    enumOk n = true := by
  subst heq
  rw [enumOk_add_eq, hrange, hlo]
  rfl

private lemma enumRangeOk_0000_200 : enumRangeOk 0 200 = true := by decide +kernel
private lemma enumRangeOk_0200_200 : enumRangeOk 200 200 = true := by decide +kernel
private lemma enumRangeOk_0400_200 : enumRangeOk 400 200 = true := by decide +kernel
private lemma enumRangeOk_0600_200 : enumRangeOk 600 200 = true := by decide +kernel
private lemma enumRangeOk_0800_200 : enumRangeOk 800 200 = true := by decide +kernel
private lemma enumRangeOk_1000_200 : enumRangeOk 1000 200 = true := by decide +kernel
private lemma enumRangeOk_1200_200 : enumRangeOk 1200 200 = true := by decide +kernel
private lemma enumRangeOk_1400_200 : enumRangeOk 1400 200 = true := by decide +kernel
private lemma enumRangeOk_1600_200 : enumRangeOk 1600 200 = true := by decide +kernel
private lemma enumRangeOk_1800_200 : enumRangeOk 1800 200 = true := by decide +kernel
private lemma enumRangeOk_2000_200 : enumRangeOk 2000 200 = true := by decide +kernel
private lemma enumRangeOk_2200_200 : enumRangeOk 2200 200 = true := by decide +kernel
private lemma enumRangeOk_2400_200 : enumRangeOk 2400 200 = true := by decide +kernel
private lemma enumRangeOk_2600_200 : enumRangeOk 2600 200 = true := by decide +kernel
private lemma enumRangeOk_2800_200 : enumRangeOk 2800 200 = true := by decide +kernel
private lemma enumRangeOk_3000_200 : enumRangeOk 3000 200 = true := by decide +kernel
private lemma enumRangeOk_3200_200 : enumRangeOk 3200 200 = true := by decide +kernel
private lemma enumRangeOk_3400_200 : enumRangeOk 3400 200 = true := by decide +kernel
private lemma enumRangeOk_3600_200 : enumRangeOk 3600 200 = true := by decide +kernel
private lemma enumRangeOk_3800_200 : enumRangeOk 3800 200 = true := by decide +kernel
private lemma enumRangeOk_4000_200 : enumRangeOk 4000 200 = true := by decide +kernel
private lemma enumRangeOk_4200_200 : enumRangeOk 4200 200 = true := by decide +kernel
private lemma enumRangeOk_4400_200 : enumRangeOk 4400 200 = true := by decide +kernel
private lemma enumRangeOk_4600_200 : enumRangeOk 4600 200 = true := by decide +kernel
private lemma enumRangeOk_4800_200 : enumRangeOk 4800 200 = true := by decide +kernel
private lemma enumRangeOk_5000_200 : enumRangeOk 5000 200 = true := by decide +kernel
private lemma enumRangeOk_5200_200 : enumRangeOk 5200 200 = true := by decide +kernel
private lemma enumRangeOk_5400_200 : enumRangeOk 5400 200 = true := by decide +kernel
private lemma enumRangeOk_5600_200 : enumRangeOk 5600 200 = true := by decide +kernel
private lemma enumRangeOk_5800_200 : enumRangeOk 5800 200 = true := by decide +kernel
private lemma enumRangeOk_6000_200 : enumRangeOk 6000 200 = true := by decide +kernel
private lemma enumRangeOk_6200_200 : enumRangeOk 6200 200 = true := by decide +kernel
private lemma enumRangeOk_6400_200 : enumRangeOk 6400 200 = true := by decide +kernel
private lemma enumRangeOk_6600_200 : enumRangeOk 6600 200 = true := by decide +kernel
private lemma enumRangeOk_6800_200 : enumRangeOk 6800 200 = true := by decide +kernel
private lemma enumRangeOk_7000_200 : enumRangeOk 7000 200 = true := by decide +kernel
private lemma enumRangeOk_7200_200 : enumRangeOk 7200 200 = true := by decide +kernel
private lemma enumRangeOk_7400_200 : enumRangeOk 7400 200 = true := by decide +kernel
private lemma enumRangeOk_7600_200 : enumRangeOk 7600 200 = true := by decide +kernel
private lemma enumRangeOk_7800_200 : enumRangeOk 7800 200 = true := by decide +kernel
private lemma enumRangeOk_8000_200 : enumRangeOk 8000 200 = true := by decide +kernel
private lemma enumRangeOk_8200_200 : enumRangeOk 8200 200 = true := by decide +kernel
private lemma enumRangeOk_8400_200 : enumRangeOk 8400 200 = true := by decide +kernel
private lemma enumRangeOk_8600_200 : enumRangeOk 8600 200 = true := by decide +kernel
private lemma enumRangeOk_8800_200 : enumRangeOk 8800 200 = true := by decide +kernel
private lemma enumRangeOk_9000_200 : enumRangeOk 9000 200 = true := by decide +kernel
private lemma enumRangeOk_9200_200 : enumRangeOk 9200 200 = true := by decide +kernel
private lemma enumRangeOk_9400_200 : enumRangeOk 9400 200 = true := by decide +kernel
private lemma enumRangeOk_9600_200 : enumRangeOk 9600 200 = true := by decide +kernel
private lemma enumRangeOk_9800_200 : enumRangeOk 9800 200 = true := by decide +kernel

/-- Kernel-checked verification that `enumOk 10000 = true`, assembled across 50 range blocks of
length `200`. -/
theorem enum_ok_10000 : enumOk 10000 = true := by
  have h := enumOk_zero
  have h := enumOk_step h enumRangeOk_0000_200 rfl
  have h := enumOk_step h enumRangeOk_0200_200 rfl
  have h := enumOk_step h enumRangeOk_0400_200 rfl
  have h := enumOk_step h enumRangeOk_0600_200 rfl
  have h := enumOk_step h enumRangeOk_0800_200 rfl
  have h := enumOk_step h enumRangeOk_1000_200 rfl
  have h := enumOk_step h enumRangeOk_1200_200 rfl
  have h := enumOk_step h enumRangeOk_1400_200 rfl
  have h := enumOk_step h enumRangeOk_1600_200 rfl
  have h := enumOk_step h enumRangeOk_1800_200 rfl
  have h := enumOk_step h enumRangeOk_2000_200 rfl
  have h := enumOk_step h enumRangeOk_2200_200 rfl
  have h := enumOk_step h enumRangeOk_2400_200 rfl
  have h := enumOk_step h enumRangeOk_2600_200 rfl
  have h := enumOk_step h enumRangeOk_2800_200 rfl
  have h := enumOk_step h enumRangeOk_3000_200 rfl
  have h := enumOk_step h enumRangeOk_3200_200 rfl
  have h := enumOk_step h enumRangeOk_3400_200 rfl
  have h := enumOk_step h enumRangeOk_3600_200 rfl
  have h := enumOk_step h enumRangeOk_3800_200 rfl
  have h := enumOk_step h enumRangeOk_4000_200 rfl
  have h := enumOk_step h enumRangeOk_4200_200 rfl
  have h := enumOk_step h enumRangeOk_4400_200 rfl
  have h := enumOk_step h enumRangeOk_4600_200 rfl
  have h := enumOk_step h enumRangeOk_4800_200 rfl
  have h := enumOk_step h enumRangeOk_5000_200 rfl
  have h := enumOk_step h enumRangeOk_5200_200 rfl
  have h := enumOk_step h enumRangeOk_5400_200 rfl
  have h := enumOk_step h enumRangeOk_5600_200 rfl
  have h := enumOk_step h enumRangeOk_5800_200 rfl
  have h := enumOk_step h enumRangeOk_6000_200 rfl
  have h := enumOk_step h enumRangeOk_6200_200 rfl
  have h := enumOk_step h enumRangeOk_6400_200 rfl
  have h := enumOk_step h enumRangeOk_6600_200 rfl
  have h := enumOk_step h enumRangeOk_6800_200 rfl
  have h := enumOk_step h enumRangeOk_7000_200 rfl
  have h := enumOk_step h enumRangeOk_7200_200 rfl
  have h := enumOk_step h enumRangeOk_7400_200 rfl
  have h := enumOk_step h enumRangeOk_7600_200 rfl
  have h := enumOk_step h enumRangeOk_7800_200 rfl
  have h := enumOk_step h enumRangeOk_8000_200 rfl
  have h := enumOk_step h enumRangeOk_8200_200 rfl
  have h := enumOk_step h enumRangeOk_8400_200 rfl
  have h := enumOk_step h enumRangeOk_8600_200 rfl
  have h := enumOk_step h enumRangeOk_8800_200 rfl
  have h := enumOk_step h enumRangeOk_9000_200 rfl
  have h := enumOk_step h enumRangeOk_9200_200 rfl
  have h := enumOk_step h enumRangeOk_9400_200 rfl
  have h := enumOk_step h enumRangeOk_9600_200 rfl
  exact enumOk_step h enumRangeOk_9800_200 rfl

/-- Completeness of the candidate list: every odd integer `L ≤ 10000` satisfying
`2 * L ≤ ∑ d ∈ L.divisors, d` belongs to `oddAbundantBelow10000`. -/
theorem odd_abundant_le_10000_mem {L : ℕ} (hle : L ≤ 10000) (hodd : Odd L)
    (hab : 2 * L ≤ ∑ d ∈ L.divisors, d) :
    L ∈ oddAbundantBelow10000 := by
  have hpos : 0 < L := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hbound : L < 101 * 101 := by omega
  have hsig : 2 * L ≤ sigma100 L := by
    rwa [sigma100_eq_sigma L hpos hbound]
  exact enumOk_sound enum_ok_10000 L hle hodd hsig

/-- Exact characterization of `oddAbundantBelow10000` as the set of odd non-deficient integers
at most `10000`. -/
theorem odd_nondeficient_le_10000_iff {L : ℕ} :
    L ≤ 10000 ∧ Odd L ∧ ¬ Nat.Deficient L ↔ L ∈ oddAbundantBelow10000 := by
  constructor
  · rintro ⟨hle, hodd, hnd⟩
    rw [deficient_iff_sum_divisors_lt] at hnd
    exact odd_abundant_le_10000_mem hle hodd (by omega)
  · intro hmem
    rcases odd_lt_abundant_of_mem_oddAbundantBelow10000 hmem with ⟨hodd, hlt, hab⟩
    rw [Nat.abundant_iff_sum_divisors] at hab
    refine ⟨hlt.le, hodd, ?_⟩
    rw [deficient_iff_sum_divisors_lt]
    omega

/-- Exact characterization of `oddAbundantBelow10000` as the set of odd abundant integers at most
`10000`. -/
theorem odd_abundant_le_10000_iff {L : ℕ} :
    L ≤ 10000 ∧ Odd L ∧ Nat.Abundant L ↔ L ∈ oddAbundantBelow10000 := by
  constructor
  · rintro ⟨hle, hodd, hab⟩
    rw [Nat.abundant_iff_sum_divisors] at hab
    exact odd_abundant_le_10000_mem hle hodd hab.le
  · intro hmem
    rcases odd_lt_abundant_of_mem_oddAbundantBelow10000 hmem with ⟨hodd, hlt, hab⟩
    exact ⟨hlt.le, hodd, hab⟩

/-- None of the 23 candidates in `oddAbundantBelow10000` is perfect. -/
theorem not_perfect_of_mem_oddAbundantBelow10000 {N : ℕ} (hN : N ∈ oddAbundantBelow10000) :
    ¬ Nat.Perfect N := by
  rcases odd_lt_abundant_of_mem_oddAbundantBelow10000 hN with ⟨hodd, _, hab⟩
  have hpos : 0 < N := by
    rcases hodd with ⟨k, hk⟩
    omega
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos]
  rw [Nat.abundant_iff_sum_divisors] at hab
  omega

/-- No odd natural number `L ≤ 10000` is perfect. -/
theorem not_perfect_of_odd_le_10000 {L : ℕ} (hodd : Odd L) (hle : L ≤ 10000) :
    ¬ Nat.Perfect L := by
  intro hperf
  have hpos : 0 < L := by
    rcases hodd with ⟨k, hk⟩
    omega
  have heq : ∑ d ∈ L.divisors, d = 2 * L :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hmem : L ∈ oddAbundantBelow10000 :=
    odd_abundant_le_10000_mem hle hodd (by omega)
  exact not_perfect_of_mem_oddAbundantBelow10000 hmem hperf

end ScannerAndEnumeration

section HeadlineExclusion

/-- Any covering of `ℤ` by finitely many congruence classes with distinct odd moduli `> 1` has
`lcm > 10000`. -/
theorem odd_covering_lcm_gt_10000
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i))
    (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ (x - a i)) :
    10000 < Finset.univ.lcm n := by
  by_contra! hle
  have hcov' : CoversInt n a := coversInt_iff.mpr hcov
  have hL_odd : Odd (Finset.univ.lcm n) := odd_lcm_of_odd n hodd
  have hL_ab : 2 * Finset.univ.lcm n ≤ ∑ d ∈ (Finset.univ.lcm n).divisors, d :=
    sum_divisors_lcm_ge_of_coversInt n a hgt hinj hcov'
  have hmem : Finset.univ.lcm n ∈ oddAbundantBelow10000 :=
    odd_abundant_le_10000_mem hle hL_odd hL_ab
  exact covering_lcm_notMem_oddAbundantBelow10000 n a hgt hinj hcov' hmem

/-- `CoversInt` phrasing of `odd_covering_lcm_gt_10000`. -/
theorem odd_coversInt_lcm_gt_10000
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i))
    (hinj : Function.Injective n) (hcov : CoversInt n a) :
    10000 < Finset.univ.lcm n :=
  odd_covering_lcm_gt_10000 n a hgt hodd hinj (coversInt_iff.mp hcov)

/-- No odd natural number `N ≤ 10000` is a covering number. -/
theorem not_isCoveringNumber_of_odd_le_10000 {N : ℕ} (hodd : Odd N) (hle : N ≤ 10000) :
    ¬ IsCoveringNumber N := by
  intro hcovN
  have hnd : ¬ Nat.Deficient N := not_deficient_of_isCoveringNumber hcovN
  have hmem : N ∈ oddAbundantBelow10000 :=
    odd_nondeficient_le_10000_iff.mp ⟨hle, hodd, hnd⟩
  exact not_isCoveringNumber_of_mem_oddAbundantBelow10000 hmem hcovN

/-- No odd natural number `N ≤ 10000` admits a covering of `[0, N)` by congruence classes with
pairwise distinct moduli `> 1` dividing `N`. -/
theorem not_coversRange_of_odd_le_10000 {ι : Type*} [Finite ι] {N : ℕ}
    (hodd : Odd N) (hle : N ≤ 10000) (d : ι → ℕ) (r : ι → ℤ)
    (hgt : ∀ i, 1 < d i) (hinj : Function.Injective d) (hdvd : ∀ i, d i ∣ N) :
    ¬ CoversRange N d r := by
  intro hcov
  have hpos : 0 < N := by
    rcases hodd with ⟨k, hk⟩
    omega
  exact not_isCoveringNumber_of_odd_le_10000 hodd hle
    (IsCoveringNumber.of_coversInt hpos hgt hinj hdvd (coversInt_of_coversRange hpos hdvd hcov))

/-- Sharpness control on the oddness hypothesis of `odd_covering_lcm_gt_10000`: dropping `hodd`
allows a finite covering of `ℤ` with distinct moduli `> 1` and `Finset.univ.lcm n = 12 ≤ 10000`.
-/
theorem exists_covering_lcm_le_10000 :
    ∃ (n : Fin 5 → ℕ) (a : Fin 5 → ℤ),
      (∀ i, 1 < n i) ∧ Function.Injective n ∧ CoversInt n a ∧ Finset.univ.lcm n ≤ 10000 :=
  ⟨erdos12Moduli, erdos12Residues, erdos12_gt_one, erdos12_injective, erdos12_coversInt,
    by rw [erdos12_lcm]; decide⟩

end HeadlineExclusion

end Papers.arxiv_2607_25628
