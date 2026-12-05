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

public import Papers.arxiv_2607_25628.Capacity

/-!
# The 23 Capacity Certificate Exclusions Below `10000` and Soundness/Limit Controls

This module formalizes the per-candidate capacity exclusions and controls of Section 4.4, Section
2.2, and Appendix A (`Table 1`) of Mian and Siddique (`arXiv:2607.25628v1`) under standard Lean
axioms: kernel-checked capacity certificates excluding all 23 odd abundant numbers below `10000`
(`no_covering_lcm_dvd_945` through `no_covering_lcm_dvd_9765`,
`covering_lcm_notMem_oddAbundantBelow10000`), soundness controls at `N = 12`
(`capacity_control_12_two_three`, `capacity_control_12_three_four`), and method-limit controls at
the first three unexcluded odd abundant stragglers `10395`, `12285`, and `17325`.

## Main declarations

- `Papers.arxiv_2607_25628.oddAbundantBelow10000`,
  `Papers.arxiv_2607_25628.oddAbundantBelow10000_length`,
  `Papers.arxiv_2607_25628.oddAbundantBelow10000_nodup`,
  `Papers.arxiv_2607_25628.forall_mem_oddAbundantBelow10000`: the 23 odd abundant numbers below
  `10000` and their oddness/abundance verification.
- `Papers.arxiv_2607_25628.no_covering_lcm_dvd_945` ..
  `Papers.arxiv_2607_25628.no_covering_lcm_dvd_9765`,
  `Papers.arxiv_2607_25628.not_isCoveringNumber_945`,
  `Papers.arxiv_2607_25628.covering_lcm_notMem_oddAbundantBelow10000`,
  `Papers.arxiv_2607_25628.not_isCoveringNumber_of_mem_oddAbundantBelow10000`: all 23 Table 1
  capacity exclusions.
- `Papers.arxiv_2607_25628.capacity_control_12_two_three`,
  `Papers.arxiv_2607_25628.capacity_control_12_three_four`,
  `Papers.arxiv_2607_25628.odd_10395`, `Papers.arxiv_2607_25628.abundant_10395`,
  `Papers.arxiv_2607_25628.odd_12285`, `Papers.arxiv_2607_25628.abundant_12285`,
  `Papers.arxiv_2607_25628.odd_17325`, `Papers.arxiv_2607_25628.abundant_17325`,
  `Papers.arxiv_2607_25628.capacity_control_10395`,
  `Papers.arxiv_2607_25628.capacity_control_12285`,
  `Papers.arxiv_2607_25628.capacity_control_17325`: soundness and straggler limit controls.

## Source correspondence

From `erdos7-odd-covering.tex` (`arXiv:2607.25628v1`):
- Section 2.2 (lines 269–279): `not_isCoveringNumber_945` and straggler controls (`odd_10395`,
  `abundant_10395`, `odd_12285`, `abundant_12285`, `odd_17325`, `abundant_17325`).
- Section 4.4 (`\label{sec:capacity}`, lines 433–450): `covering_lcm_notMem_oddAbundantBelow10000`,
  `capacity_control_12_two_three`, `capacity_control_12_three_four`, `capacity_control_10395`,
  `capacity_control_12285`, `capacity_control_17325`.
- Appendix A (`\label{app:instances}`, lines 715–760):
  `oddAbundantBelow10000` and `no_covering_lcm_dvd_945` through `no_covering_lcm_dvd_9765`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25628

open scoped BigOperators

section TwentyThreeInstances

/-- All 23 odd abundant natural numbers strictly below `10000`. -/
@[expose]
def oddAbundantBelow10000 : List ℕ :=
  [945, 1575, 2205, 2835, 3465, 4095, 4725, 5355, 5775, 5985, 6435, 6615,
   6825, 7245, 7425, 7875, 8085, 8415, 8505, 8925, 9135, 9555, 9765]

/-- There are exactly 23 odd abundant candidates below `10000`. -/
theorem oddAbundantBelow10000_length : oddAbundantBelow10000.length = 23 := by decide

/-- The 23 entries of `oddAbundantBelow10000` are pairwise distinct. -/
theorem oddAbundantBelow10000_nodup : oddAbundantBelow10000.Nodup := by decide

/-- Every entry `N ∈ oddAbundantBelow10000` is odd, strictly below `10000`, and abundant. -/
theorem forall_mem_oddAbundantBelow10000 :
    ∀ N ∈ oddAbundantBelow10000, Odd N ∧ N < 10000 ∧ Nat.Abundant N := by
  have hcheck :
      oddAbundantBelow10000.all (fun N ↦
        decide (N % 2 = 1) && decide (0 < N) && decide (N < 10000) &&
          decide (2 * N < sigma100 N)) = true := by decide +kernel
  intro N hN
  have hrow := List.all_eq_true.mp hcheck N hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  rcases hrow with ⟨⟨⟨hmod, hpos⟩, hlt⟩, hsig⟩
  refine ⟨Nat.odd_iff.mpr hmod, hlt, Nat.abundant_iff_sum_divisors.mpr ?_⟩
  rwa [← sigma100_eq_sigma N hpos (by omega)]

/-- Membership projection: every `N ∈ oddAbundantBelow10000` is odd, `< 10000`, and abundant. -/
theorem odd_lt_abundant_of_mem_oddAbundantBelow10000 {N : ℕ} (hN : N ∈ oddAbundantBelow10000) :
    Odd N ∧ N < 10000 ∧ Nat.Abundant N :=
  forall_mem_oddAbundantBelow10000 N hN

/-- Capacity exclusion at `N = 945` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_945 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 945) :=
  no_covering_lcm_dvd_of_cert 31 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 1575` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_1575 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 1575) :=
  no_covering_lcm_dvd_of_cert 40 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 2205` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_2205 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 2205) :=
  no_covering_lcm_dvd_of_cert 47 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 2835` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_2835 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 2835) :=
  no_covering_lcm_dvd_of_cert 54 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 3465` (`T = {3, 5, 7, 11}`). -/
theorem no_covering_lcm_dvd_3465 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 3465) :=
  no_covering_lcm_dvd_of_cert 59 [3, 5, 7, 11] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 4095` (`T = {3, 5, 7, 13}`). -/
theorem no_covering_lcm_dvd_4095 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 4095) :=
  no_covering_lcm_dvd_of_cert 64 [3, 5, 7, 13] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 4725` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_4725 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 4725) :=
  no_covering_lcm_dvd_of_cert 69 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 5355` (`T = {3, 5, 7, 17}`). -/
theorem no_covering_lcm_dvd_5355 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 5355) :=
  no_covering_lcm_dvd_of_cert 74 [3, 5, 7, 17] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 5775` (`T = {3, 5, 7, 11}`). -/
theorem no_covering_lcm_dvd_5775 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 5775) :=
  no_covering_lcm_dvd_of_cert 76 [3, 5, 7, 11] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 5985` (`T = {3, 5, 7, 19}`). -/
theorem no_covering_lcm_dvd_5985 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 5985) :=
  no_covering_lcm_dvd_of_cert 78 [3, 5, 7, 19] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 6435` (`T = {3, 5, 11, 13}`). -/
theorem no_covering_lcm_dvd_6435 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 6435) :=
  no_covering_lcm_dvd_of_cert 81 [3, 5, 11, 13] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 6615` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_6615 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 6615) :=
  no_covering_lcm_dvd_of_cert 82 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 6825` (`T = {3, 5, 7, 13}`). -/
theorem no_covering_lcm_dvd_6825 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 6825) :=
  no_covering_lcm_dvd_of_cert 83 [3, 5, 7, 13] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 7245` (`T = {3, 5, 7, 23}`). -/
theorem no_covering_lcm_dvd_7245 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 7245) :=
  no_covering_lcm_dvd_of_cert 86 [3, 5, 7, 23] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 7425` (`T = {3, 5, 11}`). -/
theorem no_covering_lcm_dvd_7425 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 7425) :=
  no_covering_lcm_dvd_of_cert 87 [3, 5, 11] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 7875` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_7875 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 7875) :=
  no_covering_lcm_dvd_of_cert 89 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 8085` (`T = {3, 5, 7, 11}`). -/
theorem no_covering_lcm_dvd_8085 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 8085) :=
  no_covering_lcm_dvd_of_cert 90 [3, 5, 7, 11] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 8415` (`T = {3, 5, 11, 17}`). -/
theorem no_covering_lcm_dvd_8415 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 8415) :=
  no_covering_lcm_dvd_of_cert 92 [3, 5, 11, 17] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 8505` (`T = {3, 5, 7}`). -/
theorem no_covering_lcm_dvd_8505 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 8505) :=
  no_covering_lcm_dvd_of_cert 93 [3, 5, 7] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 8925` (`T = {3, 5, 7, 17}`). -/
theorem no_covering_lcm_dvd_8925 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 8925) :=
  no_covering_lcm_dvd_of_cert 95 [3, 5, 7, 17] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 9135` (`T = {3, 5, 7, 29}`). -/
theorem no_covering_lcm_dvd_9135 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 9135) :=
  no_covering_lcm_dvd_of_cert 96 [3, 5, 7, 29] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 9555` (`T = {3, 5, 7, 13}`). -/
theorem no_covering_lcm_dvd_9555 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 9555) :=
  no_covering_lcm_dvd_of_cert 98 [3, 5, 7, 13] (by decide +kernel) n a hgt hinj hcov

/-- Capacity exclusion at `N = 9765` (`T = {3, 5, 7, 31}`). -/
theorem no_covering_lcm_dvd_9765 {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ 9765) :=
  no_covering_lcm_dvd_of_cert 99 [3, 5, 7, 31] (by decide +kernel) n a hgt hinj hcov

/-- Although `945` is abundant (hence non-deficient), `945` is not a covering number. -/
theorem not_isCoveringNumber_945 : ¬ IsCoveringNumber 945 :=
  not_isCoveringNumber_of_cert 31 [3, 5, 7] (by decide +kernel)

/-- Non-deficiency is not sufficient for `IsCoveringNumber`: `945` is positive and non-deficient,
yet is not a covering number. -/
theorem exists_not_deficient_not_isCoveringNumber :
    ∃ N : ℕ, 0 < N ∧ ¬ Nat.Deficient N ∧ ¬ IsCoveringNumber N :=
  ⟨945, by decide, not_deficient_945, not_isCoveringNumber_945⟩

private lemma no_covering_lcm_dvd_of_mem_oddAbundantBelow10000 {N : ℕ}
    (hN : N ∈ oddAbundantBelow10000) {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ N) := by
  simp only [oddAbundantBelow10000, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_covering_lcm_dvd_945 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_1575 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_2205 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_2835 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_3465 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_4095 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_4725 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_5355 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_5775 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_5985 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_6435 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_6615 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_6825 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_7245 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_7425 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_7875 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_8085 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_8415 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_8505 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_8925 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_9135 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_9555 n a hgt hinj hcov
  · exact no_covering_lcm_dvd_9765 n a hgt hinj hcov

/-- **Combined candidate-list exclusion (`covering_lcm_notMem_oddAbundantBelow10000`)**: for any
covering of `ℤ` with distinct moduli `> 1`, `Finset.univ.lcm n` does not belong to
`oddAbundantBelow10000`. -/
theorem covering_lcm_notMem_oddAbundantBelow10000
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    Finset.univ.lcm n ∉ oddAbundantBelow10000 := fun hmem ↦
  no_covering_lcm_dvd_of_mem_oddAbundantBelow10000 hmem n a hgt hinj hcov dvd_rfl

/-- None of the 23 entries of `oddAbundantBelow10000` is a covering number. -/
theorem not_isCoveringNumber_of_mem_oddAbundantBelow10000 {N : ℕ}
    (hN : N ∈ oddAbundantBelow10000) : ¬ IsCoveringNumber N := by
  rw [isCoveringNumber_iff]
  rintro ⟨_, _, n, a, hgt, hinj, hdvd, hcov⟩
  exact no_covering_lcm_dvd_of_mem_oddAbundantBelow10000 hN n a hgt hinj hcov
    (Finset.lcm_dvd fun i _ ↦ hdvd i)

end TwentyThreeInstances

section SoundnessAndStragglerControls

/-- Soundness control at `N = 12` (`T = {2, 3}`): the capacity inequality fails. -/
theorem capacity_control_12_two_three :
    ¬ (∑ d ∈ (12 : ℕ).divisors.filter (fun d ↦ 1 < d ∧ d ∉ ({2, 3} : Finset ℕ)), 12 / d <
        (12 / ∏ d ∈ ({2, 3} : Finset ℕ), d) * ∏ d ∈ ({2, 3} : Finset ℕ), (d - 1)) := by
  have h := not_capacity_ineq_of_refute (B := 4) (N := 12) (L := [2, 3]) (by decide +kernel)
  rwa [show ([2, 3] : List ℕ).toFinset = ({2, 3} : Finset ℕ) by decide] at h

/-- Soundness control at `N = 12` (`T = {3, 4}`): the capacity inequality fails. -/
theorem capacity_control_12_three_four :
    ¬ (∑ d ∈ (12 : ℕ).divisors.filter (fun d ↦ 1 < d ∧ d ∉ ({3, 4} : Finset ℕ)), 12 / d <
        (12 / ∏ d ∈ ({3, 4} : Finset ℕ), d) * ∏ d ∈ ({3, 4} : Finset ℕ), (d - 1)) := by
  have h := not_capacity_ineq_of_refute (B := 4) (N := 12) (L := [3, 4]) (by decide +kernel)
  rwa [show ([3, 4] : List ℕ).toFinset = ({3, 4} : Finset ℕ) by decide] at h

/-- The first unexcluded candidate `10395 = 3^3 * 5 * 7 * 11` is odd. -/
theorem odd_10395 : Odd 10395 := by decide

/-- The first unexcluded candidate `10395` is abundant (`σ₁(10395) = 23040 > 20790`). -/
theorem abundant_10395 : Nat.Abundant 10395 := by
  rw [Nat.abundant_iff_sum_divisors,
    ← sigmaPair_eq_sigma 102 10395 (by decide) (by decide +kernel)]
  decide +kernel

/-- The second unexcluded candidate `12285 = 3^3 * 5 * 7 * 13` is odd. -/
theorem odd_12285 : Odd 12285 := by decide

/-- The second unexcluded candidate `12285` is abundant (`σ₁(12285) = 26880 > 24570`). -/
theorem abundant_12285 : Nat.Abundant 12285 := by
  rw [Nat.abundant_iff_sum_divisors,
    ← sigmaPair_eq_sigma 111 12285 (by decide) (by decide +kernel)]
  decide +kernel

/-- The third unexcluded candidate `17325 = 3^2 * 5^2 * 7 * 11` is odd. -/
theorem odd_17325 : Odd 17325 := by decide

/-- The third unexcluded candidate `17325` is abundant (`σ₁(17325) = 38688 > 34650`). -/
theorem abundant_17325 : Nat.Abundant 17325 := by
  rw [Nat.abundant_iff_sum_divisors,
    ← sigmaPair_eq_sigma 132 17325 (by decide) (by decide +kernel)]
  decide +kernel

/-- Limit control at `N = 10395` (`T = {3, 5, 7, 11}`): the prime-family capacity inequality
fails. -/
theorem capacity_control_10395 :
    ¬ (∑ d ∈ (10395 : ℕ).divisors.filter
          (fun d ↦ 1 < d ∧ d ∉ ({3, 5, 7, 11} : Finset ℕ)), 10395 / d <
        (10395 / ∏ d ∈ ({3, 5, 7, 11} : Finset ℕ), d) *
          ∏ d ∈ ({3, 5, 7, 11} : Finset ℕ), (d - 1)) := by
  have h :=
    not_capacity_ineq_of_refute (B := 102) (N := 10395) (L := [3, 5, 7, 11]) (by decide +kernel)
  rwa [show ([3, 5, 7, 11] : List ℕ).toFinset = ({3, 5, 7, 11} : Finset ℕ) by decide] at h

/-- Limit control at `N = 12285` (`T = {3, 5, 7, 13}`): the prime-family capacity inequality
fails. -/
theorem capacity_control_12285 :
    ¬ (∑ d ∈ (12285 : ℕ).divisors.filter
          (fun d ↦ 1 < d ∧ d ∉ ({3, 5, 7, 13} : Finset ℕ)), 12285 / d <
        (12285 / ∏ d ∈ ({3, 5, 7, 13} : Finset ℕ), d) *
          ∏ d ∈ ({3, 5, 7, 13} : Finset ℕ), (d - 1)) := by
  have h :=
    not_capacity_ineq_of_refute (B := 111) (N := 12285) (L := [3, 5, 7, 13]) (by decide +kernel)
  rwa [show ([3, 5, 7, 13] : List ℕ).toFinset = ({3, 5, 7, 13} : Finset ℕ) by decide] at h

/-- Limit control at `N = 17325` (`T = {3, 5, 7, 11}`): the prime-family capacity inequality
fails. -/
theorem capacity_control_17325 :
    ¬ (∑ d ∈ (17325 : ℕ).divisors.filter
          (fun d ↦ 1 < d ∧ d ∉ ({3, 5, 7, 11} : Finset ℕ)), 17325 / d <
        (17325 / ∏ d ∈ ({3, 5, 7, 11} : Finset ℕ), d) *
          ∏ d ∈ ({3, 5, 7, 11} : Finset ℕ), (d - 1)) := by
  have h :=
    not_capacity_ineq_of_refute (B := 132) (N := 17325) (L := [3, 5, 7, 11]) (by decide +kernel)
  rwa [show ([3, 5, 7, 11] : List ℕ).toFinset = ({3, 5, 7, 11} : Finset ℕ) by decide] at h

end SoundnessAndStragglerControls

end Papers.arxiv_2607_25628
