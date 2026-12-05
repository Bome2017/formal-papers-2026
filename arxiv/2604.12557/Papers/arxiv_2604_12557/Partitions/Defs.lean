module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.PartitionStats

import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Missing Integers and Multiplicity Statistics in Unrestricted Partitions

Combinatorial foundations on `Nat.Partition n` for missing integers, minimal/second/maximal
excludants, conjugation bijections for gap-free and single-missing partitions, parts of bounded
multiplicity (`\nu_{d,<k}` and `\nu_{D,<k}`), concrete examples, and the paper's unrestricted
partition parity-bias conjectures.

## Main declarations

- `Papers.arxiv_2604_12557.missingIntegers`, `Papers.arxiv_2604_12557.missingCount`,
  `Papers.arxiv_2604_12557.missingPartitionCount`,
  `Papers.arxiv_2604_12557.missingOnePartitionCount`,
  `Papers.arxiv_2604_12557.gapFreePartitionCount`,
  `Papers.arxiv_2604_12557.evenMissingPartitionCount`,
  `Papers.arxiv_2604_12557.oddMissingPartitionCount`: missing integers `≥ j` and counting
  functions
  `P_j(n, m)`, `P(n, m)`, `\mathcal{P}^*(n)`, `\mathcal{M}_e(n)`, `\mathcal{M}_o(n)`.
- `Papers.arxiv_2604_12557.mex`, `Papers.arxiv_2604_12557.maex`,
  `Papers.arxiv_2604_12557.secondMex`,
  `Papers.arxiv_2604_12557.mex_eq_maex_iff`, `Papers.arxiv_2604_12557.secondMex_eq_maex_iff`:
  minimal, maximal, and
  second minimal excludants and coincidence characterizations for `P(n, 1)` and `P(n, 2)`.
- `Papers.arxiv_2604_12557.IsSingleTwiceDistinct`,
  `Papers.arxiv_2604_12557.singleTwiceDistinct`,
  `Papers.arxiv_2604_12557.singleTwiceDistinctCount`,
  `Papers.arxiv_2604_12557.gapFreePartitionCount_eq_card_distincts`,
  `Papers.arxiv_2604_12557.missingOnePartitionCount_one_eq_singleTwiceDistinctCount`:
  conjugation bijections
  for gap-free partitions and single-missing partitions.
- `Papers.arxiv_2604_12557.multGeCount`, `Papers.arxiv_2604_12557.multLtCount`,
  `Papers.arxiv_2604_12557.sumLargestPart`,
  `Papers.arxiv_2604_12557.sumMultGeCount`, `Papers.arxiv_2604_12557.sumMultLtCount`,
  `Papers.arxiv_2604_12557.sumPartsCount`,
  `Papers.arxiv_2604_12557.sumPartsNeCount`,
  `Papers.arxiv_2604_12557.sumLargestPart_eq_sumPartsCount`,
  `Papers.arxiv_2604_12557.sumMultLtCount_eq_sumPartsNeCount`,
  `Papers.arxiv_2604_12557.sumMissingCount_eq_sumPartsNeOne`:
  multiplicity `< k` statistics and combinatorial equinumerosity with parts different from `k`.
- `Papers.arxiv_2604_12557.parityBiasConjecture`,
  `Papers.arxiv_2604_12557.distinctBoundConjecture`: open bias
  conjectures for `\mathcal{M}_e(n)` and `\mathcal{M}_o(n)`, with concrete examples and small-`n`
  sharpness witnesses.

## Source correspondence

Corresponds to Section 2 of `Missing_integers_BES.tex`
(`arXiv:2604.12557`):

- Section 2 intro & definitions: `missingIntegers`, `missingCount`, `missingPartitionCount`,
  `missingOnePartitionCount`, `gapFreePartitionCount`, `evenMissingPartitionCount`,
  `oddMissingPartitionCount`, `mex`, `maex`, `secondMex`.
- Corollary 2.3 (combinatorial): `gapFreePartitionCount_eq_card_distincts`.
- Corollary 2.4 (`\label{P_1(n,1)GFN}`, combinatorial): `mex_eq_maex_iff`,
  `missingOnePartitionCount_one_eq_singleTwiceDistinctCount`, `card_filter_mex_eq_maex`,
  `missingOnePartitionCount_seven_one`.
- Line 159 remark: `secondMex_eq_maex_iff`.
- Conjectures 2.7 & 2.8: `parityBiasConjecture`, `distinctBoundConjecture`.
- Theorem 2.9 (`\label{Multiplicity<k}`, combinatorial) & Corollary 2.10:
  `sumLargestPart_eq_sumPartsCount`, `sumMultLtCount_eq_sumPartsNeCount`,
  `sumMissingCount_eq_sumPartsNeOne`.

## Formalization Notes

None in this module (purely combinatorial definitions and statements).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_12557

open Nat.Partition

/-! ### Private Multiset and Small-Partition Helpers -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem parts_toFinset_subset_Icc_largestPart {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinset ⊆ Finset.Icc 1 p.largestPart := by
  intro a ha
  have hamem := Multiset.mem_toFinset.mp ha
  exact Finset.mem_Icc.mpr ⟨p.parts_pos hamem, le_largestPart_of_mem hamem⟩

private theorem sum_count_sub_one_eq_card_sub {s : Multiset ℕ} :
    ∑ c ∈ s.toFinset, (s.count c - 1) = s.card - s.toFinset.card := by
  have hle : ∀ c ∈ s.toFinset, 1 ≤ s.count c := fun c hc ↦
    Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hc)
  have hadd : (∑ c ∈ s.toFinset, (s.count c - 1)) + s.toFinset.card = s.card := by
    calc (∑ c ∈ s.toFinset, (s.count c - 1)) + s.toFinset.card
        = ∑ c ∈ s.toFinset, ((s.count c - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ c ∈ s.toFinset, s.count c := Finset.sum_congr rfl fun c hc ↦
          Nat.sub_add_cancel (hle c hc)
      _ = s.card := Multiset.toFinset_sum_count_eq s
  omega

private theorem sum_eq_one_iff_exists_unique {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  classical
  constructor
  · intro hsum
    have hex : ∃ a ∈ s, 0 < f a := by
      by_contra h0
      push Not at h0
      have hzero : ∑ a ∈ s, f a = 0 :=
        Finset.sum_eq_zero fun a ha ↦ Nat.eq_zero_of_le_zero (h0 a ha)
      omega
    obtain ⟨a, ha, hpos⟩ := hex
    have hsplit : ∑ x ∈ s, f x = f a + ∑ b ∈ s.erase a, f b :=
      (Finset.add_sum_erase s f ha).symm
    have hfa_le : f a ≤ 1 := by omega
    have hfa_eq : f a = 1 := by omega
    have hrest : ∑ b ∈ s.erase a, f b = 0 := by omega
    refine ⟨a, ha, hfa_eq, fun b hb hba ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff.mp hrest) b (Finset.mem_erase.mpr ⟨hba, hb⟩)
  · rintro ⟨a, ha, hfa, hrest⟩
    rw [← Finset.add_sum_erase s f ha, hfa,
      Finset.sum_eq_zero fun b hb ↦ hrest b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1,
      add_zero]

/-! ### Missing Integers and Counting Functions -/

/-- The finset of positive integers strictly less than `p.largestPart` and at least `j` that do
not occur as parts of `p`. Using `max j 1` ensures only positive integers are included even if
`j = 0`, and equals `Finset.Ico j p.largestPart` whenever `1 ≤ j`. -/
def missingIntegers {n : ℕ} (p : Nat.Partition n) (j : ℕ) : Finset ℕ :=
  (Finset.Ico (max j 1) p.largestPart).filter (· ∉ p.parts)

/-- Definitional unfolding of `Papers.arxiv_2604_12557.missingIntegers`. -/
theorem missingIntegers_def {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    missingIntegers p j = (Finset.Ico (max j 1) p.largestPart).filter (· ∉ p.parts) := rfl

@[simp, grind =]
theorem mem_missingIntegers {n j x : ℕ} {p : Nat.Partition n} :
    x ∈ missingIntegers p j ↔ 1 ≤ x ∧ j ≤ x ∧ x < p.largestPart ∧ x ∉ p.parts := by
  simp only [missingIntegers_def, Finset.mem_filter, Finset.mem_Ico, max_le_iff]
  tauto

@[simp]
theorem missingIntegers_zero_sum {j : ℕ} (p : Nat.Partition 0) : missingIntegers p j = ∅ := by
  ext x
  simp

/-- The number of missing integers `≥ j` in a partition `p`. -/
def missingCount {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (missingIntegers p j).card

/-- Definitional unfolding of `Papers.arxiv_2604_12557.missingCount`. -/
theorem missingCount_def {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    missingCount p j = (missingIntegers p j).card := rfl

@[simp]
theorem missingCount_zero_sum {j : ℕ} (p : Nat.Partition 0) : missingCount p j = 0 := by
  simp [missingCount_def]

theorem missingCount_le_largestPart_sub {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    missingCount p j ≤ p.largestPart - max j 1 := by
  rw [missingCount_def, missingIntegers_def]
  exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico _ _)

theorem missingCount_le_pred {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) :
    missingCount p 1 ≤ n - 1 := by
  have h1 := missingCount_le_largestPart_sub p 1
  have h2 := p.largestPart_le
  omega

theorem missingIntegers_one_eq_sdiff {n : ℕ} (p : Nat.Partition n) :
    missingIntegers p 1 = Finset.Icc 1 p.largestPart \ p.parts.toFinset := by
  ext x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mem_missingIntegers, Finset.mem_sdiff, Finset.mem_Icc, Multiset.mem_toFinset]
    constructor
    · rintro ⟨hx1, _, hlt, hnot⟩
      exact ⟨⟨hx1, hlt.le⟩, hnot⟩
    · rintro ⟨⟨hx1, hle⟩, hnot⟩
      refine ⟨hx1, hx1, lt_of_le_of_ne hle ?_, hnot⟩
      intro heq
      subst heq
      exact hnot (largestPart_mem_parts hn p)

theorem missingCount_one_eq_largestPart_sub_numDistinctParts {n : ℕ} (p : Nat.Partition n) :
    missingCount p 1 = p.largestPart - p.numDistinctParts := by
  rw [missingCount_def, missingIntegers_one_eq_sdiff,
    Finset.card_sdiff_of_subset (parts_toFinset_subset_Icc_largestPart p),
    Nat.card_Icc, Nat.add_sub_cancel, numDistinctParts_def]

theorem missingCount_one_eq_conjugate_card_sub_numDistinctParts {n : ℕ} (p : Nat.Partition n) :
    missingCount p 1 = p.conjugate.parts.card - p.conjugate.numDistinctParts := by
  rw [missingCount_one_eq_largestPart_sub_numDistinctParts, card_conjugate_parts,
    numDistinctParts_conjugate]

theorem missingCount_one_eq_sum_conjugate_count_sub_one {n : ℕ} (p : Nat.Partition n) :
    missingCount p 1 = ∑ c ∈ p.conjugate.parts.toFinset, (p.conjugate.parts.count c - 1) := by
  rw [missingCount_one_eq_conjugate_card_sub_numDistinctParts, numDistinctParts_def,
    sum_count_sub_one_eq_card_sub]

/-- The number `P_j(n, m)` of partitions of `n` having exactly `m` missing integers `≥ j`. -/
def missingPartitionCount (j n m : ℕ) : ℕ :=
  #{p : Nat.Partition n | missingCount p j = m}

/-- Definitional unfolding of `Papers.arxiv_2604_12557.missingPartitionCount`. -/
theorem missingPartitionCount_def (j n m : ℕ) :
    missingPartitionCount j n m = #{p : Nat.Partition n | missingCount p j = m} := rfl

/-- The number `P(n, m) = P_1(n, m)` of partitions of `n` having exactly `m` missing integers. -/
def missingOnePartitionCount (n m : ℕ) : ℕ :=
  missingPartitionCount 1 n m

/-- Definitional unfolding of `Papers.arxiv_2604_12557.missingOnePartitionCount`. -/
theorem missingOnePartitionCount_def (n m : ℕ) :
    missingOnePartitionCount n m = missingPartitionCount 1 n m := rfl

/-- The number `\mathcal{P}^*(n) = P(n, 0)` of gap-free partitions of `n`. -/
def gapFreePartitionCount (n : ℕ) : ℕ :=
  missingOnePartitionCount n 0

/-- Definitional unfolding of `Papers.arxiv_2604_12557.gapFreePartitionCount`. -/
theorem gapFreePartitionCount_def (n : ℕ) :
    gapFreePartitionCount n = missingOnePartitionCount n 0 := rfl

@[simp]
theorem missingPartitionCount_zero_zero (j : ℕ) : missingPartitionCount j 0 0 = 1 := by
  rw [missingPartitionCount_def]
  have hf : (Finset.univ.filter fun p : Nat.Partition 0 ↦ missingCount p j = 0) =
      {default} := by
    ext p
    simp [Subsingleton.elim p default]
  rw [hf, Finset.card_singleton]

@[simp]
theorem missingPartitionCount_zero_succ (j m : ℕ) : missingPartitionCount j 0 (m + 1) = 0 := by
  rw [missingPartitionCount_def]
  have hf : (Finset.univ.filter fun p : Nat.Partition 0 ↦ missingCount p j = m + 1) = ∅ := by
    ext p
    simp
  rw [hf, Finset.card_empty]

@[simp]
theorem missingOnePartitionCount_zero_zero : missingOnePartitionCount 0 0 = 1 :=
  missingPartitionCount_zero_zero 1

@[simp]
theorem missingOnePartitionCount_zero_succ (m : ℕ) : missingOnePartitionCount 0 (m + 1) = 0 :=
  missingPartitionCount_zero_succ 1 m

@[simp]
theorem gapFreePartitionCount_zero : gapFreePartitionCount 0 = 1 :=
  missingOnePartitionCount_zero_zero

/-- The number `\mathcal{M}_e(n)` of partitions of `n` with an even number of missing integers. -/
def evenMissingPartitionCount (n : ℕ) : ℕ :=
  #{p : Nat.Partition n | Even (missingCount p 1)}

/-- Definitional unfolding of `Papers.arxiv_2604_12557.evenMissingPartitionCount`. -/
theorem evenMissingPartitionCount_def (n : ℕ) :
    evenMissingPartitionCount n = #{p : Nat.Partition n | Even (missingCount p 1)} := rfl

/-- The number `\mathcal{M}_o(n)` of partitions of `n` with an odd number of missing integers. -/
def oddMissingPartitionCount (n : ℕ) : ℕ :=
  #{p : Nat.Partition n | Odd (missingCount p 1)}

/-- Definitional unfolding of `Papers.arxiv_2604_12557.oddMissingPartitionCount`. -/
theorem oddMissingPartitionCount_def (n : ℕ) :
    oddMissingPartitionCount n = #{p : Nat.Partition n | Odd (missingCount p 1)} := rfl

@[simp]
theorem evenMissingPartitionCount_zero : evenMissingPartitionCount 0 = 1 := by
  rw [evenMissingPartitionCount_def]
  have hf : (Finset.univ.filter fun p : Nat.Partition 0 ↦ Even (missingCount p 1)) =
      {default} := by
    ext p
    simp [Subsingleton.elim p default]
  rw [hf, Finset.card_singleton]

@[simp]
theorem oddMissingPartitionCount_zero : oddMissingPartitionCount 0 = 0 := by
  rw [oddMissingPartitionCount_def]
  have hf : (Finset.univ.filter fun p : Nat.Partition 0 ↦ Odd (missingCount p 1)) = ∅ := by
    ext p
    simp
  rw [hf, Finset.card_empty]

theorem evenMissingPartitionCount_add_oddMissingPartitionCount (n : ℕ) :
    evenMissingPartitionCount n + oddMissingPartitionCount n = Fintype.card (Nat.Partition n) := by
  rw [evenMissingPartitionCount_def, oddMissingPartitionCount_def]
  simp_rw [Nat.not_even_iff_odd.symm]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem evenMissingPartitionCount_eq_sum_range (n : ℕ) :
    evenMissingPartitionCount n =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1), missingOnePartitionCount n (2 * k) := by
  rw [evenMissingPartitionCount_def]
  simp_rw [missingOnePartitionCount_def, missingPartitionCount_def]
  have hbound : ∀ p : Nat.Partition n, Even (missingCount p 1) →
      missingCount p 1 / 2 ∈ Finset.range ((n - 1) / 2 + 1) := by
    intro p _
    rw [Finset.mem_range]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hle := missingCount_le_pred hn p
      omega
  have hfib : #{p : Nat.Partition n | Even (missingCount p 1)} =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (#{p : Nat.Partition n | Even (missingCount p 1) ∧ missingCount p 1 / 2 = k}) := by
    rw [Finset.card_eq_sum_card_fiberwise (fun p hp ↦ hbound p (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, hdiv⟩
    omega
  · intro h
    refine ⟨⟨k, by omega⟩, by omega⟩

theorem oddMissingPartitionCount_eq_sum_Icc (n : ℕ) :
    oddMissingPartitionCount n =
      ∑ k ∈ Finset.Icc 1 (n / 2), missingOnePartitionCount n (2 * k - 1) := by
  rw [oddMissingPartitionCount_def]
  simp_rw [missingOnePartitionCount_def, missingPartitionCount_def]
  have hbound : ∀ p : Nat.Partition n, Odd (missingCount p 1) →
      (missingCount p 1 + 1) / 2 ∈ Finset.Icc 1 (n / 2) := by
    intro p hp
    rw [Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [missingCount_zero_sum] at hp
      exact absurd hp (by decide)
    · have hle := missingCount_le_pred hn p
      obtain ⟨r, hr⟩ := hp
      omega
  have hfib : #{p : Nat.Partition n | Odd (missingCount p 1)} =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        (#{p : Nat.Partition n | Odd (missingCount p 1) ∧ (missingCount p 1 + 1) / 2 = k}) := by
    rw [Finset.card_eq_sum_card_fiberwise (fun p hp ↦ hbound p (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, hdiv⟩
    omega
  · intro h
    refine ⟨⟨k - 1, by omega⟩, by omega⟩

/-! ### Minimal, Second Minimal, and Maximal Excludants (`mex`, `secondMex`, `maex`) -/

private theorem excludant_set_nonempty {n : ℕ} (p : Nat.Partition n) :
    ((Finset.Icc 1 (p.largestPart + 1)).filter (· ∉ p.parts)).Nonempty := by
  refine ⟨p.largestPart + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
  intro hmem
  have hle := le_largestPart_of_mem hmem
  omega

/-- The minimal excludant `mex(p)` of a partition `p`: the least positive integer not occurring
as a part of `p`. When `p` is gap-free, `mex(p) = p.largestPart + 1`. -/
def mex {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.Icc 1 (p.largestPart + 1)).filter (· ∉ p.parts)).min.getD (p.largestPart + 1)

theorem mex_def {n : ℕ} (p : Nat.Partition n) :
    mex p =
      ((Finset.Icc 1 (p.largestPart + 1)).filter (· ∉ p.parts)).min.getD
        (p.largestPart + 1) := rfl

private theorem mex_eq_min' {n : ℕ} (p : Nat.Partition n) :
    mex p =
      ((Finset.Icc 1 (p.largestPart + 1)).filter (· ∉ p.parts)).min'
        (excludant_set_nonempty p) := by
  have hne := excludant_set_nonempty p
  rw [mex_def, ← Finset.coe_min' hne]
  rfl

theorem mex_pos {n : ℕ} (p : Nat.Partition n) : 0 < mex p := by
  have hmem := Finset.min'_mem _ (excludant_set_nonempty p)
  rw [← mex_eq_min', Finset.mem_filter, Finset.mem_Icc] at hmem
  exact hmem.1.1

theorem mex_notMem_parts {n : ℕ} (p : Nat.Partition n) : mex p ∉ p.parts := by
  have hmem := Finset.min'_mem _ (excludant_set_nonempty p)
  rw [← mex_eq_min', Finset.mem_filter] at hmem
  exact hmem.2

theorem mex_le_largestPart_add_one {n : ℕ} (p : Nat.Partition n) :
    mex p ≤ p.largestPart + 1 := by
  have hmem := Finset.min'_mem _ (excludant_set_nonempty p)
  rw [← mex_eq_min', Finset.mem_filter, Finset.mem_Icc] at hmem
  exact hmem.1.2

theorem mex_le_of_notMem {n k : ℕ} {p : Nat.Partition n} (hk1 : 1 ≤ k) (hknot : k ∉ p.parts) :
    mex p ≤ k := by
  rcases le_or_gt k (p.largestPart + 1) with hle | hgt
  · rw [mex_eq_min']
    exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hle⟩, hknot⟩)
  · exact (mex_le_largestPart_add_one p).trans hgt.le

theorem lt_mex_mem_parts {n k : ℕ} {p : Nat.Partition n} (hk1 : 1 ≤ k) (hk : k < mex p) :
    k ∈ p.parts := by
  by_contra hnot
  exact absurd (mex_le_of_notMem hk1 hnot) (not_le.mpr hk)

theorem mex_eq_largestPart_add_one_iff {n : ℕ} {p : Nat.Partition n} :
    mex p = p.largestPart + 1 ↔ missingCount p 1 = 0 := by
  rw [missingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro heq x hx
    rw [mem_missingIntegers] at hx
    have hmem := lt_mex_mem_parts hx.1 (by omega : x < mex p)
    exact hx.2.2.2 hmem
  · intro hnone
    refine le_antisymm (mex_le_largestPart_add_one p) ?_
    by_contra hlt
    push Not at hlt
    have hlt' : mex p ≤ p.largestPart := by omega
    rcases eq_or_lt_of_le hlt' with heq | hstrict
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := mex_pos p; simp at heq; omega
      · exact mex_notMem_parts p (heq ▸ largestPart_mem_parts hn p)
    · exact hnone (mex p)
        (mem_missingIntegers.mpr ⟨mex_pos p, mex_pos p, hstrict, mex_notMem_parts p⟩)

/-- The maximal excludant `maex(p)` of a partition `p`: the largest nonnegative integer strictly
less than `p.largestPart` not occurring as a part of `p` (equal to `0` when `p` is gap-free). -/
def maex {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.range p.largestPart).filter (· ∉ p.parts)).max.getD 0

theorem maex_def {n : ℕ} (p : Nat.Partition n) :
    maex p = ((Finset.range p.largestPart).filter (· ∉ p.parts)).max.getD 0 := rfl

private theorem maex_eq_max' {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    maex p = ((Finset.range p.largestPart).filter (· ∉ p.parts)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (largestPart_pos hn p),
        fun h0 ↦ (p.parts_pos h0).ne' rfl⟩⟩ := by
  let s := (Finset.range p.largestPart).filter (· ∉ p.parts)
  have hne : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (largestPart_pos hn p), fun h0 ↦ (p.parts_pos h0).ne' rfl⟩⟩
  rw [maex_def, ← Finset.coe_max' hne]
  rfl

@[simp]
theorem maex_zero_sum (p : Nat.Partition 0) : maex p = 0 := by
  simp [maex_def]
  rfl

theorem maex_lt_largestPart {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    maex p < p.largestPart := by
  rw [maex_eq_max' hn p]
  have hmem := Finset.max'_mem ((Finset.range p.largestPart).filter (· ∉ p.parts))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (largestPart_pos hn p),
      fun h0 ↦ (p.parts_pos h0).ne' rfl⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  exact hmem.1

theorem maex_notMem_parts {n : ℕ} (p : Nat.Partition n) : maex p ∉ p.parts := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [maex_eq_max' hn p]
    have hmem := Finset.max'_mem ((Finset.range p.largestPart).filter (· ∉ p.parts))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (largestPart_pos hn p),
        fun h0 ↦ (p.parts_pos h0).ne' rfl⟩⟩
    exact (Finset.mem_filter.mp hmem).2

theorem le_maex_of_missing {n k : ℕ} {p : Nat.Partition n} (hk : k ∈ missingIntegers p 1) :
    k ≤ maex p := by
  rw [mem_missingIntegers] at hk
  have hn : 0 < n := by
    have h1 : 1 ≤ p.largestPart := by omega
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 p.largestPart_le)
  rw [maex_eq_max' hn p]
  exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.2.2.1, hk.2.2.2⟩)

theorem maex_pos_iff {n : ℕ} {p : Nat.Partition n} : 0 < maex p ↔ 0 < missingCount p 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [missingCount_def, Finset.card_pos]
    constructor
    · intro hpos
      refine ⟨maex p, mem_missingIntegers.mpr
        ⟨hpos, hpos, maex_lt_largestPart hn p, maex_notMem_parts p⟩⟩
    · rintro ⟨k, hk⟩
      have hk' := mem_missingIntegers.mp hk
      exact lt_of_lt_of_le hk'.1 (le_maex_of_missing hk)

theorem maex_eq_zero_iff {n : ℕ} {p : Nat.Partition n} : maex p = 0 ↔ missingCount p 1 = 0 := by
  have := maex_pos_iff (p := p)
  omega

theorem maex_mem_missingIntegers_of_pos {n : ℕ} {p : Nat.Partition n}
    (hpos : 0 < missingCount p 1) : maex p ∈ missingIntegers p 1 := by
  have hmaex := maex_pos_iff.mpr hpos
  have hn : 0 < n := by
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    have hk' := mem_missingIntegers.mp hk
    have h1 : 1 ≤ p.largestPart := by omega
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 p.largestPart_le)
  exact mem_missingIntegers.mpr
    ⟨hmaex, hmaex, maex_lt_largestPart hn p, maex_notMem_parts p⟩

private theorem secondMex_set_nonempty {n : ℕ} (p : Nat.Partition n) :
    ((Finset.Icc (mex p + 1) (p.largestPart + 2)).filter (· ∉ p.parts)).Nonempty := by
  refine ⟨p.largestPart + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩⟩
  · have := mex_le_largestPart_add_one p; omega
  · intro hmem; have := le_largestPart_of_mem hmem; omega

/-- The second minimal excludant `secondMex(p)` of a partition `p`: the second smallest positive
integer not occurring as a part of `p`. -/
def secondMex {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.Icc (mex p + 1) (p.largestPart + 2)).filter (· ∉ p.parts)).min.getD
    (p.largestPart + 2)

theorem secondMex_def {n : ℕ} (p : Nat.Partition n) :
    secondMex p =
      ((Finset.Icc (mex p + 1) (p.largestPart + 2)).filter (· ∉ p.parts)).min.getD
        (p.largestPart + 2) := rfl

private theorem secondMex_eq_min' {n : ℕ} (p : Nat.Partition n) :
    secondMex p =
      ((Finset.Icc (mex p + 1) (p.largestPart + 2)).filter (· ∉ p.parts)).min'
        (secondMex_set_nonempty p) := by
  have hne := secondMex_set_nonempty p
  rw [secondMex_def, ← Finset.coe_min' hne]
  rfl

theorem mex_lt_secondMex {n : ℕ} (p : Nat.Partition n) : mex p < secondMex p := by
  have hmem := Finset.min'_mem _ (secondMex_set_nonempty p)
  rw [← secondMex_eq_min', Finset.mem_filter, Finset.mem_Icc] at hmem
  omega

theorem secondMex_notMem_parts {n : ℕ} (p : Nat.Partition n) : secondMex p ∉ p.parts := by
  have hmem := Finset.min'_mem _ (secondMex_set_nonempty p)
  rw [← secondMex_eq_min', Finset.mem_filter] at hmem
  exact hmem.2

theorem secondMex_le_of_gt_mex_notMem {n k : ℕ} {p : Nat.Partition n}
    (hk : mex p < k) (hknot : k ∉ p.parts) : secondMex p ≤ k := by
  rcases le_or_gt k (p.largestPart + 2) with hle | hgt
  · rw [secondMex_eq_min']
    exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hle⟩, hknot⟩)
  · have hmem := Finset.min'_mem _ (secondMex_set_nonempty p)
    rw [← secondMex_eq_min', Finset.mem_filter, Finset.mem_Icc] at hmem
    omega

/-- Minimal and maximal excludants coincide if and only if the partition has exactly one missing
integer (Corollary 2.4). -/
theorem mex_eq_maex_iff {n : ℕ} {p : Nat.Partition n} :
    mex p = maex p ↔ missingCount p 1 = 1 := by
  constructor
  · intro heq
    have hpos : 0 < missingCount p 1 := maex_pos_iff.mp (heq ▸ mex_pos p)
    have hmaex_mem : maex p ∈ missingIntegers p 1 := maex_mem_missingIntegers_of_pos hpos
    have hsub : missingIntegers p 1 = {maex p} := by
      ext k
      rw [Finset.mem_singleton]
      refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ hmaex_mem⟩
      have hk' := mem_missingIntegers.mp hk
      have h1 : mex p ≤ k := mex_le_of_notMem hk'.1 hk'.2.2.2
      have h2 : k ≤ maex p := le_maex_of_missing hk
      omega
    rw [missingCount_def, hsub, Finset.card_singleton]
  · intro hcard
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hamem : a ∈ missingIntegers p 1 := ha ▸ Finset.mem_singleton_self a
    have ha' := mem_missingIntegers.mp hamem
    have h1 : mex p ≤ a := mex_le_of_notMem ha'.1 ha'.2.2.2
    have h2 : a ≤ maex p := le_maex_of_missing hamem
    have hpos : 0 < missingCount p 1 := by omega
    have hmaex_mem : maex p ∈ missingIntegers p 1 := maex_mem_missingIntegers_of_pos hpos
    have hm_eq : maex p = a := Finset.mem_singleton.mp (ha ▸ hmaex_mem)
    have hm_mex : mex p ∈ missingIntegers p 1 :=
      mem_missingIntegers.mpr ⟨mex_pos p, mex_pos p, h1.trans_lt ha'.2.2.1, mex_notMem_parts p⟩
    have hx_eq : mex p = a := Finset.mem_singleton.mp (ha ▸ hm_mex)
    exact hx_eq.trans hm_eq.symm

/-- Second minimal excludant and maximal excludant coincide if and only if the partition has
exactly two missing integers (Section 2 remark). -/
theorem secondMex_eq_maex_iff {n : ℕ} {p : Nat.Partition n} :
    secondMex p = maex p ↔ missingCount p 1 = 2 := by
  constructor
  · intro heq
    have hpos : 0 < missingCount p 1 :=
      maex_pos_iff.mp (heq ▸ (mex_pos p).trans (mex_lt_secondMex p))
    have hmaex_mem := maex_mem_missingIntegers_of_pos hpos
    have hmaex' := mem_missingIntegers.mp hmaex_mem
    have hm_lt : mex p < p.largestPart := (mex_lt_secondMex p).trans (heq ▸ hmaex'.2.2.1)
    have hm_mem : mex p ∈ missingIntegers p 1 :=
      mem_missingIntegers.mpr ⟨mex_pos p, mex_pos p, hm_lt, mex_notMem_parts p⟩
    have hsub : missingIntegers p 1 = {mex p, maex p} := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        have hk' := mem_missingIntegers.mp hk
        have hle1 : mex p ≤ k := mex_le_of_notMem hk'.1 hk'.2.2.2
        have hle2 : k ≤ maex p := le_maex_of_missing hk
        rcases eq_or_lt_of_le hle1 with rfl | hgt
        · exact Or.inl rfl
        · have hle_sec := secondMex_le_of_gt_mex_notMem hgt hk'.2.2.2
          omega
      · rintro (rfl | rfl)
        · exact hm_mem
        · exact hmaex_mem
    rw [missingCount_def, hsub, Finset.card_pair (heq ▸ (mex_lt_secondMex p).ne)]
  · intro hcard
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
    have ha_mem : a ∈ missingIntegers p 1 := by rw [hset]; simp
    have hb_mem : b ∈ missingIntegers p 1 := by rw [hset]; simp
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (by rw [hset, Finset.pair_comm]) hb_mem ha_mem (by omega)
    have ha' := mem_missingIntegers.mp ha_mem
    have hb' := mem_missingIntegers.mp hb_mem
    have hpos : 0 < missingCount p 1 := by omega
    have hmaex_mem := maex_mem_missingIntegers_of_pos hpos
    have hmaex_ab : maex p = a ∨ maex p = b := by
      have hm := hmaex_mem; rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have hmaex_eq : maex p = b := by
      rcases hmaex_ab with h1 | h1
      · have := le_maex_of_missing hb_mem; omega
      · exact h1
    have hm_mem : mex p ∈ missingIntegers p 1 :=
      mem_missingIntegers.mpr
        ⟨mex_pos p, mex_pos p, (mex_le_of_notMem ha'.1 ha'.2.2.2).trans_lt (hlt.trans hb'.2.2.1),
          mex_notMem_parts p⟩
    have hm_ab : mex p = a ∨ mex p = b := by
      have hm := hm_mem; rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have hm_eq : mex p = a := by
      rcases hm_ab with h1 | h1
      · exact h1
      · have := mex_le_of_notMem ha'.1 ha'.2.2.2; omega
    have hsec_le : secondMex p ≤ b := secondMex_le_of_gt_mex_notMem (hm_eq ▸ hlt) hb'.2.2.2
    have hn : 0 < n := (hb'.1.trans hb'.2.2.1.le).trans p.largestPart_le
    have hsec_lt : secondMex p < p.largestPart := hsec_le.trans_lt hb'.2.2.1
    have hsec_mem : secondMex p ∈ missingIntegers p 1 :=
      mem_missingIntegers.mpr
        ⟨(mex_pos p).trans (mex_lt_secondMex p), (mex_pos p).trans (mex_lt_secondMex p),
          hsec_lt, secondMex_notMem_parts p⟩
    have hsec_ab : secondMex p = a ∨ secondMex p = b := by
      have hm := hsec_mem; rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    have hsec_eq : secondMex p = b := by
      rcases hsec_ab with h1 | h1
      · have := mex_lt_secondMex p; omega
      · exact h1
    exact hsec_eq.trans hmaex_eq.symm

/-! ### Conjugation Bijections for Gap-Free and Single-Missing Partitions -/

/-- A partition `p` satisfies `IsSingleTwiceDistinct` if one part occurs twice and every other part
occurs once (multiplicity `1`). -/
def IsSingleTwiceDistinct {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ a ∈ p.parts, p.parts.count a = 2 ∧ ∀ b ∈ p.parts, b ≠ a → p.parts.count b = 1

theorem isSingleTwiceDistinct_def {n : ℕ} (p : Nat.Partition n) :
    IsSingleTwiceDistinct p ↔
      ∃ a ∈ p.parts, p.parts.count a = 2 ∧ ∀ b ∈ p.parts, b ≠ a → p.parts.count b = 1 := Iff.rfl

instance instDecidableIsSingleTwiceDistinct {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSingleTwiceDistinct p) :=
  decidable_of_iff
    (∃ a ∈ p.parts.toFinset, p.parts.count a = 2 ∧
      ∀ b ∈ p.parts.toFinset, b ≠ a → p.parts.count b = 1)
    (by simp only [Multiset.mem_toFinset]; rfl)

/-- The finset of partitions of `n` in which exactly one part repeats twice and all other parts
occur once. -/
def singleTwiceDistinct (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsSingleTwiceDistinct

theorem singleTwiceDistinct_def (n : ℕ) :
    singleTwiceDistinct n = Finset.univ.filter IsSingleTwiceDistinct := rfl

@[simp, grind =]
theorem mem_singleTwiceDistinct {n : ℕ} {p : Nat.Partition n} :
    p ∈ singleTwiceDistinct n ↔ IsSingleTwiceDistinct p := by
  simp [singleTwiceDistinct_def]

/-- The number of partitions of `n` in which one part occurs twice and all other parts occur
once. -/
def singleTwiceDistinctCount (n : ℕ) : ℕ :=
  (singleTwiceDistinct n).card

theorem singleTwiceDistinctCount_def (n : ℕ) :
    singleTwiceDistinctCount n = (singleTwiceDistinct n).card := rfl

theorem missingCount_one_eq_zero_iff_conjugate_mem_distincts {n : ℕ} {p : Nat.Partition n} :
    missingCount p 1 = 0 ↔ p.conjugate ∈ distincts n := by
  rw [missingCount_one_eq_sum_conjugate_count_sub_one, Finset.sum_eq_zero_iff, distincts,
    Finset.mem_filter, Multiset.nodup_iff_count_le_one]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h c
    by_cases hc : c ∈ p.conjugate.parts
    · have h1 := h c (Multiset.mem_toFinset.mpr hc)
      omega
    · exact (Multiset.count_eq_zero_of_notMem hc).le.trans (Nat.zero_le 1)
  · intro h c hc
    have h1 := h c
    omega

theorem missingCount_one_eq_one_iff_conjugate_isSingleTwiceDistinct {n : ℕ}
    {p : Nat.Partition n} :
    missingCount p 1 = 1 ↔ IsSingleTwiceDistinct p.conjugate := by
  rw [missingCount_one_eq_sum_conjugate_count_sub_one, sum_eq_one_iff_exists_unique,
    isSingleTwiceDistinct_def]
  constructor
  · rintro ⟨a, ha, hfa, hrest⟩
    refine ⟨a, Multiset.mem_toFinset.mp ha, by omega, fun b hb hba ↦ ?_⟩
    have hfb := hrest b (Multiset.mem_toFinset.mpr hb) hba
    have hpos := Multiset.one_le_count_iff_mem.mpr hb
    omega
  · rintro ⟨a, ha, hfa, hrest⟩
    refine ⟨a, Multiset.mem_toFinset.mpr ha, by omega, fun b hb hba ↦ ?_⟩
    have hfb := hrest b (Multiset.mem_toFinset.mp hb) hba
    omega

/-- **Corollary 2.3 (combinatorial)**: The number of gap-free partitions of `n` equals the number
of partitions of `n` into distinct parts. -/
theorem gapFreePartitionCount_eq_card_distincts (n : ℕ) :
    gapFreePartitionCount n = (distincts n).card := by
  rw [gapFreePartitionCount_def, missingOnePartitionCount_def, missingPartitionCount_def]
  refine Finset.card_bij (fun (p : Nat.Partition n) _ ↦ p.conjugate) ?_ ?_ ?_
  · intro p hp
    exact missingCount_one_eq_zero_iff_conjugate_mem_distincts.mp (Finset.mem_filter.mp hp).2
  · intro p₁ _ p₂ _ h
    simpa using congrArg conjugate h
  · intro q hq
    refine ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, conjugate_conjugate q⟩
    exact missingCount_one_eq_zero_iff_conjugate_mem_distincts.mpr
      (by simpa [conjugate_conjugate] using hq)

/-- **Corollary 2.4 (combinatorial)**: The number `P(n, 1)` of partitions of `n` with one missing
integer equals the number of partitions of `n` in which one part repeats twice and all other parts
occur once. -/
theorem missingOnePartitionCount_one_eq_singleTwiceDistinctCount (n : ℕ) :
    missingOnePartitionCount n 1 = singleTwiceDistinctCount n := by
  rw [missingOnePartitionCount_def, missingPartitionCount_def, singleTwiceDistinctCount_def,
    singleTwiceDistinct_def]
  refine Finset.card_bij (fun (p : Nat.Partition n) _ ↦ p.conjugate) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      missingCount_one_eq_one_iff_conjugate_isSingleTwiceDistinct.mp (Finset.mem_filter.mp hp).2⟩
  · intro p₁ _ p₂ _ h
    simpa using congrArg conjugate h
  · intro q hq
    refine ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, conjugate_conjugate q⟩
    rw [missingCount_one_eq_one_iff_conjugate_isSingleTwiceDistinct, conjugate_conjugate]
    exact (Finset.mem_filter.mp hq).2

/-- The number of partitions of `n` whose `mex` and `maex` coincide equals `P(n, 1)`. -/
theorem card_filter_mex_eq_maex (n : ℕ) :
    #{p : Nat.Partition n | mex p = maex p} = missingOnePartitionCount n 1 := by
  rw [missingOnePartitionCount_def, missingPartitionCount_def]
  congr 1
  ext p
  simp [mex_eq_maex_iff]

/-! ### Multiplicity `< k` Statistics (Theorem 2.9 & Corollary 2.10) -/

/-- The number `\nu_{d, \ge k}(p)` of distinct part sizes in `p` occurring with multiplicity at
least `k`. -/
def multGeCount {n : ℕ} (p : Nat.Partition n) (k : ℕ) : ℕ :=
  #{i ∈ p.parts.toFinset | k ≤ p.parts.count i}

theorem multGeCount_def {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    multGeCount p k = #{i ∈ p.parts.toFinset | k ≤ p.parts.count i} := rfl

theorem multGeCount_le_numDistinctParts {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    multGeCount p k ≤ p.numDistinctParts := by
  rw [multGeCount_def, numDistinctParts_def]
  exact Finset.card_filter_le _ _

theorem multGeCount_le_largestPart {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    multGeCount p k ≤ p.largestPart :=
  (multGeCount_le_numDistinctParts p k).trans p.numDistinctParts_le_largestPart

/-- The number `\nu_{d, < k}(p) = \ell(p) - \nu_{d, \ge k}(p)` of positive integers `≤ \ell(p)`
occurring in `p` fewer than `k` times. -/
def multLtCount {n : ℕ} (p : Nat.Partition n) (k : ℕ) : ℕ :=
  p.largestPart - multGeCount p k

theorem multLtCount_def {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    multLtCount p k = p.largestPart - multGeCount p k := rfl

theorem multLtCount_eq_card_filter {n k : ℕ} (hk : 1 ≤ k) (p : Nat.Partition n) :
    multLtCount p k = #{i ∈ Finset.Icc 1 p.largestPart | p.parts.count i < k} := by
  have hsub : p.parts.toFinset.filter (fun i ↦ k ≤ p.parts.count i) =
      (Finset.Icc 1 p.largestPart).filter (fun i ↦ k ≤ p.parts.count i) := by
    ext i
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hcnt⟩
      exact ⟨⟨p.parts_pos hi, le_largestPart_of_mem hi⟩, hcnt⟩
    · rintro ⟨_, hcnt⟩
      exact ⟨Multiset.count_pos.mp (lt_of_lt_of_le hk hcnt), hcnt⟩
  rw [multLtCount_def, multGeCount_def, hsub]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 p.largestPart)
    (fun i ↦ k ≤ p.parts.count i)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hpart
  simp_rw [not_le] at hpart
  omega

theorem multLtCount_one_eq_missingCount {n : ℕ} (p : Nat.Partition n) :
    multLtCount p 1 = missingCount p 1 := by
  rw [multLtCount_eq_card_filter le_rfl, missingCount_def, missingIntegers_one_eq_sdiff]
  congr 1
  ext i
  simp [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Multiset.mem_toFinset,
    Multiset.count_eq_zero]

/-- Total largest part `\sigma L(n) = \sum_{p \in \mathcal{P}(n)} \ell(p)`. -/
def sumLargestPart (n : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, p.largestPart

theorem sumLargestPart_def (n : ℕ) :
    sumLargestPart n = ∑ p : Nat.Partition n, p.largestPart := rfl

/-- Total count `\nu_{D, \ge k}(n)` of distinct parts with multiplicity `≥ k` over all partitions
of `n`. -/
def sumMultGeCount (n k : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, multGeCount p k

theorem sumMultGeCount_def (n k : ℕ) :
    sumMultGeCount n k = ∑ p : Nat.Partition n, multGeCount p k := rfl

/-- Total count `\nu_{D, < k}(n)` of positive integers `≤ \ell(p)` appearing `< k` times over all
partitions of `n`. -/
def sumMultLtCount (n k : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, multLtCount p k

theorem sumMultLtCount_def (n k : ℕ) :
    sumMultLtCount n k = ∑ p : Nat.Partition n, multLtCount p k := rfl

/-- Total number of parts `t(n)` in all partitions of `n`. -/
def sumPartsCount (n : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, p.parts.card

theorem sumPartsCount_def (n : ℕ) :
    sumPartsCount n = ∑ p : Nat.Partition n, p.parts.card := rfl

/-- Total number of parts different from `k` in all partitions of `n`. -/
def sumPartsNeCount (n k : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, (p.parts.filter (· ≠ k)).card

theorem sumPartsNeCount_def (n k : ℕ) :
    sumPartsNeCount n k = ∑ p : Nat.Partition n, (p.parts.filter (· ≠ k)).card := rfl

/-- By conjugation, `\sigma L(n) = t(n)` (the sum of largest parts equals the total number of
parts in all partitions of `n`). -/
theorem sumLargestPart_eq_sumPartsCount (n : ℕ) : sumLargestPart n = sumPartsCount n := by
  rw [sumLargestPart_def, sumPartsCount_def]
  have hbij : (∑ p : Nat.Partition n, p.largestPart) =
      ∑ p : Nat.Partition n, p.conjugate.parts.card :=
    Finset.sum_congr rfl fun p _ ↦ (card_conjugate_parts p).symm
  rw [hbij]
  exact Fintype.sum_equiv
    { toFun := conjugate, invFun := conjugate,
      left_inv := conjugate_conjugate, right_inv := conjugate_conjugate }
    _ _ fun _ ↦ rfl

theorem sumMultGeCount_le_sumLargestPart (n k : ℕ) :
    sumMultGeCount n k ≤ sumLargestPart n :=
  Finset.sum_le_sum fun p _ ↦ multGeCount_le_largestPart p k

theorem sumMultLtCount_eq_sub (n k : ℕ) :
    sumMultLtCount n k = sumLargestPart n - sumMultGeCount n k := by
  rw [sumMultLtCount_def, sumLargestPart_def, sumMultGeCount_def]
  have hadd : (∑ p : Nat.Partition n, multLtCount p k) +
      (∑ p : Nat.Partition n, multGeCount p k) = ∑ p : Nat.Partition n, p.largestPart := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [multLtCount_def]
    exact Nat.sub_add_cancel (multGeCount_le_largestPart p k)
  omega

private def eraseReplicateEquiv {n m i : ℕ} (hi : 1 ≤ i) (hmi : m * i ≤ n) :
    {p : Nat.Partition n // m ≤ p.parts.count i} ≃ Nat.Partition (n - m * i) where
  toFun p :=
    { parts := p.1.parts - Multiset.replicate m i
      parts_pos := fun hx ↦ p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
      parts_sum := by
        have hle : Multiset.replicate m i ≤ p.1.parts := Multiset.le_iff_count.mpr fun a ↦ by
          by_cases ha : a = i
          · subst ha; simpa using p.2
          · simp [Multiset.count_replicate, Ne.symm ha]
        have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.parts_sum] at hadd
        omega }
  invFun q :=
    ⟨{ parts := Multiset.replicate m i + q.parts
       parts_pos := fun hx ↦ by
         rcases Multiset.mem_add.mp hx with hx | hx
         · rw [(Multiset.mem_replicate.mp hx).2]; exact hi
         · exact q.parts_pos hx
       parts_sum := by
         rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum]
         omega },
      by
        rw [Multiset.count_add, Multiset.count_replicate]
        simp⟩
  left_inv p := by
    have hle : Multiset.replicate m i ≤ p.1.parts := Multiset.le_iff_count.mpr fun a ↦ by
      by_cases ha : a = i
      · subst ha; simpa using p.2
      · simp [Multiset.count_replicate, Ne.symm ha]
    exact Subtype.ext (Nat.Partition.ext (by
      change Multiset.replicate m i + (p.1.parts - Multiset.replicate m i) = p.1.parts
      rw [add_comm, Multiset.sub_add_cancel hle]))
  right_inv q := Nat.Partition.ext (by
    change (Multiset.replicate m i + q.parts) - Multiset.replicate m i = q.parts
    exact add_tsub_cancel_left _ _)

theorem card_filter_le_count {n m i : ℕ} (hi : 1 ≤ i) :
    #{p : Nat.Partition n | m ≤ p.parts.count i} =
      if m * i ≤ n then Fintype.card (Nat.Partition (n - m * i)) else 0 := by
  split_ifs with hmi
  · rw [← Fintype.card_coe]
    exact Fintype.card_congr
      ((Equiv.subtypeEquivRight fun p ↦ by simp).trans (eraseReplicateEquiv hi hmi))
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hcnt : m ≤ p.parts.count i := (Finset.mem_filter.mp hp).2
    have hle : Multiset.replicate m i ≤ p.parts := Multiset.le_iff_count.mpr fun a ↦ by
      by_cases ha : a = i
      · subst ha; simpa using hcnt
      · simp [Multiset.count_replicate, Ne.symm ha]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
    have hsum := congrArg Multiset.sum ht
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    omega

theorem sumMultGeCount_eq_sum_count {n k : ℕ} (hk : 1 ≤ k) :
    sumMultGeCount n k = ∑ p : Nat.Partition n, p.parts.count k := by
  have h1 : sumMultGeCount n k =
      ∑ i ∈ Finset.Icc 1 n, #{p : Nat.Partition n | k ≤ p.parts.count i} := by
    rw [sumMultGeCount_def]
    have hsub : ∀ p : Nat.Partition n,
        multGeCount p k = ∑ i ∈ Finset.Icc 1 n, if k ≤ p.parts.count i then 1 else 0 := by
      intro p
      rw [multGeCount_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_subset (Finset.filter_subset_filter _
        ((parts_toFinset_subset_Icc_largestPart p).trans
          (Finset.Icc_subset_Icc_right p.largestPart_le))) fun i hi hni ↦ ?_
      exfalso
      have hi' := Finset.mem_filter.mp hi
      have himem : i ∈ p.parts.toFinset :=
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le hk hi'.2))
      exact hni (Finset.mem_filter.mpr ⟨himem, hi'.2⟩)
    simp_rw [hsub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  have h2 : ∑ p : Nat.Partition n, p.parts.count k =
      ∑ m ∈ Finset.Icc 1 n, #{p : Nat.Partition n | m ≤ p.parts.count k} := by
    have hsub : ∀ p : Nat.Partition n,
        p.parts.count k = ∑ m ∈ Finset.Icc 1 n, if m ≤ p.parts.count k then 1 else 0 := by
      intro p
      have hle : p.parts.count k ≤ n := (Multiset.count_le_card k p.parts).trans p.card_parts_le
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 n).filter (fun m ↦ m ≤ p.parts.count k) =
          Finset.Icc 1 (p.parts.count k) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one]
    conv_lhs => arg 2; ext p; rw [hsub p]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_filter]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [card_filter_le_count hi1, card_filter_le_count hk, mul_comm k i]

/-- **Theorem 2.9 (combinatorial)**: For any positive integer `k`, the total number
`\nu_{D, < k}(n)` of distinct integers `≤ \ell(p)` appearing fewer than `k` times across all
partitions of `n` equals the total number of parts different from `k` across all partitions
of `n`. -/
theorem sumMultLtCount_eq_sumPartsNeCount {n k : ℕ} (hk : 0 < k) :
    sumMultLtCount n k = sumPartsNeCount n k := by
  rw [sumMultLtCount_eq_sub, sumLargestPart_eq_sumPartsCount, sumMultGeCount_eq_sum_count hk,
    sumPartsCount_def, sumPartsNeCount_def]
  have hle : ∀ p : Nat.Partition n, p.parts.count k ≤ p.parts.card := fun p ↦
    Multiset.count_le_card k p.parts
  have hadd : (∑ p : Nat.Partition n, (p.parts.filter (· ≠ k)).card) +
      (∑ p : Nat.Partition n, p.parts.count k) = ∑ p : Nat.Partition n, p.parts.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsplit := congrArg Multiset.card (Multiset.filter_add_not (· ≠ k) p.parts)
    rw [Multiset.card_add] at hsplit
    have hnot : (p.parts.filter (fun x ↦ ¬ x ≠ k)).card = p.parts.count k := by
      simp_rw [not_not, Multiset.count_eq_card_filter_eq, eq_comm]
    omega
  have hsumle : (∑ p : Nat.Partition n, p.parts.count k) ≤
      ∑ p : Nat.Partition n, p.parts.card := Finset.sum_le_sum fun p _ ↦ hle p
  omega

/-- **Corollary 2.10**: The total number of missing integers across all partitions of `n` equals
the total number of parts different from `1` across all partitions of `n`. -/
theorem sumMissingCount_eq_sumPartsNeOne (n : ℕ) :
    ∑ p : Nat.Partition n, missingCount p 1 = sumPartsNeCount n 1 := by
  have h := sumMultLtCount_eq_sumPartsNeCount (n := n) Nat.one_pos
  rw [sumMultLtCount_def] at h
  simpa only [multLtCount_one_eq_missingCount] using h

/-! ### Concrete Paper Examples and Open Conjectures -/

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    exact sort_parts_four p
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 4 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_five :
    (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    exact sort_parts_five p
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 5 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private def enumPartsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, m + 1 =>
    enumPartsAux fuel (n + 1) m ++
      if m + 1 ≤ n + 1 then (enumPartsAux fuel (n - m) (m + 1)).map ((m + 1) :: ·) else []

private theorem mem_enumPartsAux_iff {fuel n m : ℕ} (hfuel : n + m < fuel) {l : List ℕ} :
    l ∈ enumPartsAux fuel n m ↔
      l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 0 < a ∧ a ≤ m) ∧ l.sum = n := by
  induction fuel generalizing n m l with
  | zero => omega
  | succ fuel ih =>
    cases m with
    | zero =>
      cases n with
      | zero =>
        simp only [enumPartsAux, List.mem_singleton]
        constructor
        · rintro rfl; simp
        · rintro ⟨_, ha, _⟩
          cases l with
          | nil => rfl
          | cons x xs => have h := ha x List.mem_cons_self; omega
      | succ n =>
        simp only [enumPartsAux, List.not_mem_nil, false_iff, not_and]
        intro _ ha hsum
        cases l with
        | nil => simp at hsum
        | cons x xs => have h := ha x List.mem_cons_self; omega
    | succ m =>
      cases n with
      | zero =>
        simp only [enumPartsAux, List.mem_singleton]
        constructor
        · rintro rfl; simp
        · rintro ⟨_, ha, hsum⟩
          cases l with
          | nil => rfl
          | cons x xs =>
            have hx := (ha x List.mem_cons_self).1
            simp only [List.sum_cons] at hsum
            omega
      | succ n =>
        rw [enumPartsAux, List.mem_append]
        constructor
        · rintro (hl | hl)
          · obtain ⟨hp, ha, hs⟩ := (ih (by omega)).mp hl
            exact ⟨hp, fun a ha' ↦ ⟨(ha a ha').1, (ha a ha').2.trans (Nat.le_succ m)⟩, hs⟩
          · split_ifs at hl with hle
            · rw [List.mem_map] at hl
              obtain ⟨t, ht, rfl⟩ := hl
              obtain ⟨hp, ha, hs⟩ := (ih (by omega)).mp ht
              refine ⟨List.pairwise_cons.mpr ⟨fun b hb ↦ (ha b hb).2, hp⟩, ?_, ?_⟩
              · intro a ha'
                rcases List.mem_cons.mp ha' with rfl | hat
                · exact ⟨Nat.succ_pos m, le_rfl⟩
                · exact ha a hat
              · simp only [List.sum_cons, hs]
                omega
            · simp at hl
        · rintro ⟨hp, ha, hs⟩
          by_cases hhead : ∀ a ∈ l, a ≤ m
          · exact Or.inl ((ih (by omega)).mpr ⟨hp, fun a ha' ↦ ⟨(ha a ha').1, hhead a ha'⟩, hs⟩)
          · push Not at hhead
            obtain ⟨x, hxm, hgt⟩ := hhead
            cases l with
            | nil => simp at hxm
            | cons y ys =>
              have hy_ge : y = m + 1 := by
                have hy1 := (ha y List.mem_cons_self).2
                rcases List.mem_cons.mp hxm with rfl | hys
                · omega
                · have := (List.pairwise_cons.mp hp).1 x hys
                  omega
              subst hy_ge
              have hle : m + 1 ≤ n + 1 := by
                simp only [List.sum_cons] at hs; omega
              right
              rw [ite_eq_left hle, List.mem_map]
              refine ⟨ys, (ih (by omega)).mpr ⟨(List.pairwise_cons.mp hp).2,
                fun a ha' ↦ ha a (List.mem_cons_of_mem _ ha'), ?_⟩, rfl⟩
              simp only [List.sum_cons] at hs
              omega

private theorem image_sort_parts_eq_enumPartsAux (n : ℕ) :
    (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      (enumPartsAux (2 * n + 1) n n).toFinset := by
  ext w
  rw [Finset.mem_image, List.mem_toFinset, mem_enumPartsAux_iff (by omega)]
  constructor
  · rintro ⟨p, _, rfl⟩
    refine ⟨Multiset.pairwise_sort _ _, fun a ha ↦ ?_, ?_⟩
    · have ham : a ∈ p.parts := (Multiset.mem_sort _).mp ha
      exact ⟨p.parts_pos ham, p.le_of_mem_parts ham⟩
    · rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  · rintro ⟨hp, ha, hs⟩
    exact ⟨ofList n w (fun a ha' ↦ (ha a ha').1) hs, Finset.mem_univ _, sort_coe_of_pairwise hp⟩

private theorem image_sort_parts_seven :
    (Finset.univ : Finset (Nat.Partition 7)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 2, 2, 1],
        [3, 1, 1, 1, 1], [3, 2, 1, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1, 1], [4, 2, 1],
        [4, 3], [5, 1, 1], [5, 2], [6, 1], [7]} := by
  rw [image_sort_parts_eq_enumPartsAux 7]
  have heq : enumPartsAux 15 7 7 =
      [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 2, 2, 1],
        [3, 1, 1, 1, 1], [3, 2, 1, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1, 1], [4, 2, 1],
        [4, 3], [5, 1, 1], [5, 2], [6, 1], [7]] := rfl
  have hsingle : ∀ x : List ℕ, insert x (∅ : Finset (List ℕ)) = {x} := fun x ↦ by simp
  rw [heq]
  simp only [List.toFinset_cons, List.toFinset_nil, hsingle]

private theorem largestPart_eq_foldr_sort {n : ℕ} (p : Nat.Partition n) :
    p.largestPart = (p.parts.sort (· ≥ ·)).foldr max 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [largestPart_zero]
  · have hmem : p.largestPart ∈ p.parts.sort (· ≥ ·) := by
      simpa [Multiset.mem_sort] using largestPart_mem_parts hn p
    have hle : ∀ a ∈ p.parts.sort (· ≥ ·), a ≤ p.largestPart := fun a ha ↦
      le_largestPart_of_mem (by simpa [Multiset.mem_sort] using ha)
    have hfold : ∀ (l : List ℕ), (∀ a ∈ l, a ≤ p.largestPart) →
        l.foldr max 0 ≤ p.largestPart := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldr_cons, max_le_iff]
        exact ⟨hl x (List.mem_cons_self), ih fun a ha ↦ hl a (List.mem_cons_of_mem x ha)⟩
    have hge : ∀ (l : List ℕ), p.largestPart ∈ l → p.largestPart ≤ l.foldr max 0 := fun l hl ↦ by
      induction l with
      | nil => simp at hl
      | cons x xs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hxs
        · exact le_max_left _ _
        · exact (ih hxs).trans (le_max_right _ _)
    exact le_antisymm (hge _ hmem) (hfold _ hle)

private theorem missingCount_one_eq_of_sort {n : ℕ} (p : Nat.Partition n) :
    missingCount p 1 =
      (#(Finset.Ico 1 ((p.parts.sort (· ≥ ·)).foldr max 0) |>.filter
        (· ∉ p.parts.sort (· ≥ ·)))) := by
  rw [missingCount_def, missingIntegers_def, max_self, largestPart_eq_foldr_sort p]
  congr 1
  ext x
  simp [Multiset.mem_sort]

private theorem multLtCount_eq_of_sort {n k : ℕ} (hk : 1 ≤ k) (p : Nat.Partition n) :
    multLtCount p k =
      #(Finset.Icc 1 ((p.parts.sort (· ≥ ·)).foldr max 0) |>.filter
        fun i ↦ (p.parts.sort (· ≥ ·)).count i < k) := by
  rw [multLtCount_eq_card_filter hk, largestPart_eq_foldr_sort p]
  congr 1
  ext i
  simp [← Multiset.coe_count, Multiset.sort_eq]

/-- Paper example (Section 2): `P_1(5, 1) = 2` (the partitions `3 + 2` and `3 + 1 + 1`). -/
theorem missingPartitionCount_one_five_one : missingPartitionCount 1 5 1 = 2 := by
  rw [missingPartitionCount_def, Finset.card_filter]
  have hrew : (∑ p : Nat.Partition 5, if missingCount p 1 = 1 then 1 else 0) =
      ∑ w ∈ (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)),
        if (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w))) = 1 then 1 else 0 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ sort_parts_injective h)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [missingCount_one_eq_of_sort p]
  rw [hrew, image_sort_parts_five]
  decide

/-- Paper example (Section 2, line 157): for `n = 7`, `P(7, 1) = 4` (single-missing partitions
`4+2+1`, `3+3+1`, `3+2+2`, `3+1+1+1+1`), equal to the count `4` of partitions where one part
occurs twice and all others once (`5+1+1`, `3+3+1`, `3+2+2`, `3+2+1+1`). -/
theorem missingOnePartitionCount_seven_one :
    missingOnePartitionCount 7 1 = 4 ∧ singleTwiceDistinctCount 7 = 4 := by
  have h1 : missingOnePartitionCount 7 1 = 4 := by
    rw [missingOnePartitionCount_def, missingPartitionCount_def, Finset.card_filter]
    have hrew : (∑ p : Nat.Partition 7, if missingCount p 1 = 1 then 1 else 0) =
        ∑ w ∈ (Finset.univ : Finset (Nat.Partition 7)).image (fun p ↦ p.parts.sort (· ≥ ·)),
          if (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w))) = 1 then 1 else 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ sort_parts_injective h)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [missingCount_one_eq_of_sort p]
    rw [hrew, image_sort_parts_seven]
    decide
  exact ⟨h1, (missingOnePartitionCount_one_eq_singleTwiceDistinctCount 7).symm.trans h1⟩

/-- Paper example (Subsection 2.4): for `n = 4` and `k = 2`, `\nu_{D, < 2}(4) = 9`, equinumerous
with the number of parts different from `2` in all partitions of `4`. -/
theorem sumMultLtCount_four_two :
    sumMultLtCount 4 2 = 9 ∧ sumPartsNeCount 4 2 = 9 := by
  have h1 : sumMultLtCount 4 2 = 9 := by
    rw [sumMultLtCount_def]
    have hrew : (∑ p : Nat.Partition 4, multLtCount p 2) =
        ∑ w ∈ (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)),
          #(Finset.Icc 1 (w.foldr max 0) |>.filter fun i ↦ w.count i < 2) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ sort_parts_injective h)]
      exact Finset.sum_congr rfl fun p _ ↦ multLtCount_eq_of_sort (by decide) p
    rw [hrew, image_sort_parts_four]
    decide
  exact ⟨h1, (sumMultLtCount_eq_sumPartsNeCount (n := 4) (k := 2) (by decide)).symm.trans h1⟩

/-- **Conjecture 2.7** (`parityBiasConjecture`): For every integer `n > 34`, the number of
partitions of `n` with an even number of missing integers exceeds the number with an odd number
of missing integers: `\mathcal{M}_o(n) < \mathcal{M}_e(n)`. -/
def parityBiasConjecture : Prop :=
  ∀ n : ℕ, 34 < n → oddMissingPartitionCount n < evenMissingPartitionCount n

theorem parityBiasConjecture_def :
    parityBiasConjecture ↔
      ∀ n : ℕ, 34 < n → oddMissingPartitionCount n < evenMissingPartitionCount n := Iff.rfl

/-- **Conjecture 2.8** (`distinctBoundConjecture`): For every integer `n > 10`,
`\mathcal{M}_e(n) - \mathcal{M}_o(n) < q(n)`, where `q(n) = #(distincts n)`. -/
def distinctBoundConjecture : Prop :=
  ∀ n : ℕ, 10 < n →
    (evenMissingPartitionCount n : ℤ) - oddMissingPartitionCount n < ((distincts n).card : ℤ)

theorem distinctBoundConjecture_def :
    distinctBoundConjecture ↔
      ∀ n : ℕ, 10 < n →
        (evenMissingPartitionCount n : ℤ) - oddMissingPartitionCount n < ((distincts n).card : ℤ) :=
  Iff.rfl

/-- Threshold sharpness witness for `parityBiasConjecture`: at `n = 4`, `\mathcal{M}_e(4) = 2 < 3 =
\mathcal{M}_o(4)`, so the lower threshold `34 < n` cannot be dropped to all `n ≥ 1`. -/
theorem not_oddMissing_lt_evenMissing_four :
    ¬ (oddMissingPartitionCount 4 < evenMissingPartitionCount 4) := by
  have he : evenMissingPartitionCount 4 = 2 := by
    rw [evenMissingPartitionCount_def, Finset.card_filter]
    have hrew : (∑ p : Nat.Partition 4, if Even (missingCount p 1) then 1 else 0) =
        ∑ w ∈ (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)),
          if Even (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w))) then 1 else 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ sort_parts_injective h)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [missingCount_one_eq_of_sort p]
    rw [hrew, image_sort_parts_four]
    decide
  have ho : oddMissingPartitionCount 4 = 3 := by
    have htot := evenMissingPartitionCount_add_oddMissingPartitionCount 4
    have hcard : Fintype.card (Nat.Partition 4) = 5 := by
      rw [← Finset.card_univ,
        ← Finset.card_image_of_injective Finset.univ (sort_parts_injective (n := 4)),
        image_sort_parts_four]
      decide
    omega
  omega

/-- Threshold sharpness witness for `distinctBoundConjecture`: at `n = 5`,
`\mathcal{M}_e(5) - \mathcal{M}_o(5) = 3 = q(5)`, so the strict inequality fails for `n = 5`. -/
theorem not_evenMissing_sub_oddMissing_lt_distincts_five :
    ¬ ((evenMissingPartitionCount 5 : ℤ) - oddMissingPartitionCount 5 <
      ((distincts 5).card : ℤ)) := by
  have he : evenMissingPartitionCount 5 = 5 := by
    rw [evenMissingPartitionCount_def, Finset.card_filter]
    have hrew : (∑ p : Nat.Partition 5, if Even (missingCount p 1) then 1 else 0) =
        ∑ w ∈ (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)),
          if Even (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w))) then 1 else 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ sort_parts_injective h)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [missingCount_one_eq_of_sort p]
    rw [hrew, image_sort_parts_five]
    decide
  have ho : oddMissingPartitionCount 5 = 2 := by
    have htot := evenMissingPartitionCount_add_oddMissingPartitionCount 5
    have hcard : Fintype.card (Nat.Partition 5) = 7 := by
      rw [← Finset.card_univ,
        ← Finset.card_image_of_injective Finset.univ (sort_parts_injective (n := 5)),
        image_sort_parts_five]
      decide
    omega
  have hq : (distincts 5).card = 3 := by
    rw [← gapFreePartitionCount_eq_card_distincts, gapFreePartitionCount_def,
      missingOnePartitionCount_def, missingPartitionCount_def, Finset.card_filter]
    have hrew : (∑ p : Nat.Partition 5, if missingCount p 1 = 0 then 1 else 0) =
        ∑ w ∈ (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)),
          if (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w))) = 0 then 1 else 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ sort_parts_injective h)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [missingCount_one_eq_of_sort p]
    rw [hrew, image_sort_parts_five]
    decide
  omega

end Papers.arxiv_2604_12557
