module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_23521/README.md. -/

public import Papers.arxiv_2607_23521.FiveSummandCovering
public import Papers.arxiv_2607_23521.ModFourCriterion
public import Papers.arxiv_2607_23521.RegularCovering

/-!
# Exact Classification of Primitive Dyck Additive Representations

This module combines the regular six-summand covering for multiples of `4`, the full context-free
five-summand covering for `Pset`, the mod-`4` summand criterion, and the finite certificates to
prove the complete classification of positive even integers requiring more than six primitive Dyck
summands (`arXiv:2607.23521v1`). All declarations live in `namespace Papers.arxiv_2607_23521`.

## Main declarations

- `four_mul_mem_NpDPos_of_mem_Pset`, `fiftyTwo_mem_NpDPos`, `fiftySix_mem_NpDPos`,
  `twoHundredForty_mem_NpDPos`: transfer from `Pset` into `NpDPos` and concrete witnesses.
- `mem_boundedSumset_NpDPos_iff_NpDSmallSet_of_lt_100`, `fortyFour_mem_seven_NpDPos`,
  `small_multiples_of_four`, `repCount_44`: classification of positive multiples of `4` below `100`
  showing `44` is the unique exception to six-summand representability and satisfies `r(44) = 7`.
- `exceptionalSetSeven`, `exceptionalSetSeven_def`, `mem_exceptionalSetSeven_iff`,
  `mem_seven_NpDPos_of_mem_exceptionalSetSeven`: the ten seven-summand exceptional integers
  `{34, 44, 98, 154, 198, 202, 206, 838, 842, 846}` and their explicit seven-summand witnesses.
- `repCount_le_six_of_mod4_eq_two_of_ge_850`, `repCount_le_six_of_even_ge_848`,
  `notMem_six_NpDPos_mod4_eq_two_le_846_iff`, `six_lt_repCount_iff`, `repCount_eq_seven_iff`,
  `repCount_le_six_of_not_exceptional`: complete case analysis for `r(N) > 6`.
- `threshold_848`, `threshold_848_repCount`, `classification`: complete classification of values of
  `r(N)` exceeding six and sharp eventual threshold `848`.
- `every_even_mem_eight_NpD`, `notMem_seven_NpD_iff_eq_46`, `cor_eight`,
  `NpD_exact_relative_order_eight`: every nonnegative even integer is a sum of at most eight
  elements of `NpD`, `46` is the unique even integer not representable by at most seven, and `NpD`
  is a relative additive basis of exact order `8` for `evenNatSet`.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 1 (, lines 164–176) and Section 5 (lines 1168–1210):
    `exceptionalSetSeven`, `six_lt_repCount_iff`, `repCount_eq_seven_iff`,
    `repCount_le_six_of_not_exceptional`, `classification`.
  - Section 5 (, lines 1128–1147): `fortyFour_mem_seven_NpDPos`,
    `small_multiples_of_four`, `repCount_44`.
  - Section 5 (, lines 1212–1220): `threshold_848`, `threshold_848_repCount`.
  - Section 5 (, lines 1222–1245): `every_even_mem_eight_NpD`,
    `notMem_seven_NpD_iff_eq_46`, `cor_eight`, `NpD_exact_relative_order_eight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise

/-! ### 1. Transfer from `Pset` to `NpDPos` and Small Witnesses -/

/-- If `p ∈ Pset`, then `4 * p ∈ NpDPos`. -/
theorem four_mul_mem_NpDPos_of_mem_Pset {p : ℕ} (hp : p ∈ Pset) : 4 * p ∈ NpDPos := by
  have h3 : 3 ≤ p := three_le_of_mem_Pset hp
  exact mem_NpDPos_of_mem_NpD_of_pos (mem_Pset_iff.mp hp).1 (by omega)

/-- `52 = 4 * 13` belongs to `NpDPos`. -/
theorem fiftyTwo_mem_NpDPos : 52 ∈ NpDPos :=
  four_mul_mem_NpDPos_of_mem_Pset (p := 13) (LSet_subset_Pset (mem_LSet.mpr (by decide)))

/-- `56 = 4 * 14` belongs to `NpDPos`. -/
theorem fiftySix_mem_NpDPos : 56 ∈ NpDPos :=
  four_mul_mem_NpDPos_of_mem_Pset (p := 14) (LSet_subset_Pset (mem_LSet.mpr (by decide)))

/-- `240 = 4 * 60` belongs to `NpDPos`. -/
theorem twoHundredForty_mem_NpDPos : 240 ∈ NpDPos :=
  four_mul_mem_NpDPos_of_mem_Pset (p := 60) (LSet_subset_Pset (mem_LSet.mpr (by decide)))

private lemma mem_seven_NpDPos_of_list {a₁ a₂ a₃ a₄ a₅ a₆ a₇ n : ℕ}
    (h₁ : a₁ ∈ NpDPos) (h₂ : a₂ ∈ NpDPos) (h₃ : a₃ ∈ NpDPos) (h₄ : a₄ ∈ NpDPos)
    (h₅ : a₅ ∈ NpDPos) (h₆ : a₆ ∈ NpDPos) (h₇ : a₇ ∈ NpDPos)
    (hsum : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ = n) : n ∈ 7 • NpDPos := by
  have hmem : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ∈ 7 • NpDPos := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, succ_nsmul]
    refine Set.add_mem_add ?_ h₇
    rw [show (6 : ℕ) = 5 + 1 from rfl, succ_nsmul]
    refine Set.add_mem_add ?_ h₆
    rw [show (5 : ℕ) = 4 + 1 from rfl, succ_nsmul]
    refine Set.add_mem_add ?_ h₅
    rw [show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul]
    refine Set.add_mem_add ?_ h₄
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul]
    refine Set.add_mem_add ?_ h₃
    rw [two_nsmul]
    exact Set.add_mem_add h₁ h₂
  rwa [hsum] at hmem

/-! ### 2. Small Multiples of Four -/

/-- For `N < 100`, sums of at most `k` elements of `NpDPos` coincide with sums of at most `k`
elements of `NpDSmallSet = {2, 12, 52, 56}`. -/
theorem mem_boundedSumset_NpDPos_iff_NpDSmallSet_of_lt_100 {k N : ℕ} (hN : N < 100) :
    N ∈ boundedSumset k NpDPos ↔ N ∈ boundedSumset k NpDSmallSet := by
  have hsub : NpDSmallSet ⊆ NpDPos := by
    rw [← NpDPos_inter_Iio_100_eq]
    exact Set.inter_subset_left
  constructor
  · intro hmem
    rw [mem_boundedSumset_iff_exists_fin_sum] at hmem ⊢
    obtain ⟨j, hjk, x, hx, hsum⟩ := hmem
    refine ⟨j, hjk, x, fun p ↦ ?_, hsum⟩
    have hxp_le : x p ≤ N := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    have hxp_inter : x p ∈ NpDPos ∩ Set.Iio 100 := ⟨hx p, lt_of_le_of_lt hxp_le hN⟩
    rwa [NpDPos_inter_Iio_100_eq] at hxp_inter
  · exact fun h ↦ boundedSumset_subset_of_subset k hsub h

/-- Explicit seven-summand representation `44 = 12 + 12 + 12 + 2 + 2 + 2 + 2`. -/
theorem fortyFour_mem_seven_NpDPos : 44 ∈ 7 • NpDPos :=
  mem_seven_NpDPos_of_list twelve_mem_NpDPos twelve_mem_NpDPos twelve_mem_NpDPos
    two_mem_NpDPos two_mem_NpDPos two_mem_NpDPos two_mem_NpDPos rfl

/-- Among positive multiples of `4` below `100`, `44` is the unique integer not representable as a
sum of at most six positive primitive Dyck numbers. -/
theorem small_multiples_of_four {N : ℕ} (hpos : 0 < N) (hlt : N < 100) (h4 : 4 ∣ N) :
    N ∉ boundedSumset 6 NpDPos ↔ N = 44 := by
  rw [mem_boundedSumset_NpDPos_iff_NpDSmallSet_of_lt_100 hlt, boundedSumset_def]
  exact small_multiples_of_four_fin_check N hpos hlt h4

/-- Exact primitive Dyck summand count `r(44) = 7`. -/
theorem repCount_44 : repCount 44 = 7 := by
  have heven : Even 44 := ⟨22, rfl⟩
  have hle : repCount 44 ≤ 7 := repCount_le fortyFour_mem_seven_NpDPos
  have hnot6 : ¬ repCount 44 ≤ 6 := by
    rw [repCount_le_iff_mem_boundedSumset heven 6]
    exact (small_multiples_of_four (by decide) (by decide) (by decide)).mpr rfl
  omega

/-! ### 3. Seven-Summand Exceptional Set -/

/-- The ten positive even integers requiring exactly seven positive primitive Dyck summands:
`{34, 44, 98, 154, 198, 202, 206, 838, 842, 846}`. -/
def exceptionalSetSeven : Set ℕ :=
  {34, 44, 98, 154, 198, 202, 206, 838, 842, 846}

/-- Definitional equality for `exceptionalSetSeven`. -/
theorem exceptionalSetSeven_def :
    exceptionalSetSeven = {34, 44, 98, 154, 198, 202, 206, 838, 842, 846} :=
  rfl

/-- Membership characterization for `exceptionalSetSeven`. -/
@[simp, grind =]
theorem mem_exceptionalSetSeven_iff {N : ℕ} :
    N ∈ exceptionalSetSeven ↔
      N = 34 ∨ N = 44 ∨ N = 98 ∨ N = 154 ∨ N = 198 ∨ N = 202 ∨ N = 206 ∨
        N = 838 ∨ N = 842 ∨ N = 846 := by
  simp [exceptionalSetSeven]

/-- Every element of `exceptionalSetSeven` is a sum of seven positive primitive Dyck numbers. -/
theorem mem_seven_NpDPos_of_mem_exceptionalSetSeven {N : ℕ} (hN : N ∈ exceptionalSetSeven) :
    N ∈ 7 • NpDPos := by
  rcases mem_exceptionalSetSeven_iff.mp hN with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_seven_NpDPos_of_list twelve_mem_NpDPos twelve_mem_NpDPos
      two_mem_NpDPos two_mem_NpDPos two_mem_NpDPos two_mem_NpDPos two_mem_NpDPos rfl
  · exact fortyFour_mem_seven_NpDPos
  · exact mem_seven_NpDPos_of_list fiftySix_mem_NpDPos twelve_mem_NpDPos twelve_mem_NpDPos
      twelve_mem_NpDPos two_mem_NpDPos two_mem_NpDPos two_mem_NpDPos rfl
  · exact mem_seven_NpDPos_of_list fiftyTwo_mem_NpDPos fiftyTwo_mem_NpDPos twelve_mem_NpDPos
      twelve_mem_NpDPos twelve_mem_NpDPos twelve_mem_NpDPos two_mem_NpDPos rfl
  · exact mem_seven_NpDPos_of_list fiftySix_mem_NpDPos fiftyTwo_mem_NpDPos fiftyTwo_mem_NpDPos
      twelve_mem_NpDPos twelve_mem_NpDPos twelve_mem_NpDPos two_mem_NpDPos rfl
  · exact mem_seven_NpDPos_of_list fiftySix_mem_NpDPos fiftySix_mem_NpDPos fiftyTwo_mem_NpDPos
      twelve_mem_NpDPos twelve_mem_NpDPos twelve_mem_NpDPos two_mem_NpDPos rfl
  · exact mem_seven_NpDPos_of_list fiftySix_mem_NpDPos fiftySix_mem_NpDPos fiftySix_mem_NpDPos
      twelve_mem_NpDPos twelve_mem_NpDPos twelve_mem_NpDPos two_mem_NpDPos rfl
  · exact mem_seven_NpDPos_of_list twoHundredForty_mem_NpDPos twoHundredForty_mem_NpDPos
      twoHundredForty_mem_NpDPos fiftyTwo_mem_NpDPos fiftyTwo_mem_NpDPos
      twelve_mem_NpDPos two_mem_NpDPos rfl
  · exact mem_seven_NpDPos_of_list twoHundredForty_mem_NpDPos twoHundredForty_mem_NpDPos
      twoHundredForty_mem_NpDPos fiftySix_mem_NpDPos fiftyTwo_mem_NpDPos
      twelve_mem_NpDPos two_mem_NpDPos rfl
  · exact mem_seven_NpDPos_of_list twoHundredForty_mem_NpDPos twoHundredForty_mem_NpDPos
      twoHundredForty_mem_NpDPos fiftySix_mem_NpDPos fiftySix_mem_NpDPos
      twelve_mem_NpDPos two_mem_NpDPos rfl

/-! ### 4. Complete Classification -/

/-- Every integer `N ≡ 2 (mod 4)` with `N ≥ 850` satisfies `repCount N ≤ 6`. -/
theorem repCount_le_six_of_mod4_eq_two_of_ge_850 {N : ℕ} (hmod : N % 4 = 2) (hge : 850 ≤ N) :
    repCount N ≤ 6 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = 4 * m + 2 := ⟨N / 4, by omega⟩
  rw [repCount_le_six_of_mod4_eq_two_iff]
  exact Or.inl (Or.inl (Ici_212_subset_boundedSumset_five_Pset (by omega : 212 ≤ m)))

/-- Every even integer `N ≥ 848` satisfies `repCount N ≤ 6`. -/
theorem repCount_le_six_of_even_ge_848 {N : ℕ} (heven : Even N) (hge : 848 ≤ N) :
    repCount N ≤ 6 := by
  have hmod : N % 4 = 0 ∨ N % 4 = 2 := by
    obtain ⟨k, rfl⟩ := heven
    omega
  rcases hmod with h0 | h2
  · exact repCount_le_six_of_dvd_four_of_ge_100 (Nat.dvd_of_mod_eq_zero h0) (by omega)
  · exact repCount_le_six_of_mod4_eq_two_of_ge_850 h2 (by omega)

/-- Classification of `4 * m + 2` for `m ≤ 211` not representable by at most six positive primitive
Dyck numbers. -/
theorem notMem_six_NpDPos_mod4_eq_two_le_846_iff {m : ℕ} (hm : m ≤ 211) :
    4 * m + 2 ∉ boundedSumset 6 NpDPos ↔ 4 * m + 2 = 46 ∨ 4 * m + 2 ∈ exceptionalSetSeven := by
  rw [mem_boundedSumset_six_NpDPos_iff]
  have hcover :
      m ∈ boundedSumset 5 Pset ∪ ((1 + ·) '' boundedSumset 3 Pset) ∪
          ((2 + ·) '' boundedSumset 1 Pset) ↔
        m ∈ boundedSumset 5 LSet ∪ ((1 + ·) '' boundedSumset 3 LSet) ∪
          ((2 + ·) '' boundedSumset 1 LSet) := by
    simp only [Set.mem_union, Set.mem_image]
    constructor
    · rintro ((h5 | ⟨q, hq, hqm⟩) | ⟨q, hq, hqm⟩)
      · exact Or.inl (Or.inl ((mem_boundedSumset_Pset_iff_LSet_of_le_211 hm).mp h5))
      · exact Or.inl (Or.inr ⟨q, (mem_boundedSumset_Pset_iff_LSet_of_le_211 (by omega)).mp hq, hqm⟩)
      · exact Or.inr ⟨q, (mem_boundedSumset_Pset_iff_LSet_of_le_211 (by omega)).mp hq, hqm⟩
    · rintro ((h5 | ⟨q, hq, hqm⟩) | ⟨q, hq, hqm⟩)
      · exact Or.inl (Or.inl ((mem_boundedSumset_Pset_iff_LSet_of_le_211 hm).mpr h5))
      · exact Or.inl (Or.inr
          ⟨q, (mem_boundedSumset_Pset_iff_LSet_of_le_211 (by omega)).mpr hq, hqm⟩)
      · exact Or.inr ⟨q, (mem_boundedSumset_Pset_iff_LSet_of_le_211 (by omega)).mpr hq, hqm⟩
  rw [hcover, notMem_six_cover_LSet_iff hm, mem_exceptionalSetSeven_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- A positive even integer `N` satisfies `6 < repCount N` if and only if `N = 46` or
`N ∈ exceptionalSetSeven`. -/
theorem six_lt_repCount_iff {N : ℕ} (heven : Even N) (hpos : 0 < N) :
    6 < repCount N ↔ N = 46 ∨ N ∈ exceptionalSetSeven := by
  have hgt : 6 < repCount N ↔ N ∉ boundedSumset 6 NpDPos := by
    rw [← repCount_le_iff_mem_boundedSumset heven 6]
    omega
  rw [hgt]
  have hmod : N % 4 = 0 ∨ N % 4 = 2 := by
    obtain ⟨k, rfl⟩ := heven
    omega
  rcases hmod with h0 | h2
  · have h4 : 4 ∣ N := Nat.dvd_of_mod_eq_zero h0
    by_cases h100 : 100 ≤ N
    · have hmem : N ∈ boundedSumset 6 NpDPos := by
        rw [boundedSumset_NpDPos_eq_nsmul_NpD]
        exact four_mul_mem_six_NpD_of_ge_100 h4 h100
      simp only [hmem, not_true_eq_false, false_iff, not_or, mem_exceptionalSetSeven_iff]
      omega
    · rw [small_multiples_of_four hpos (by omega) h4, mem_exceptionalSetSeven_iff]
      omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = 4 * m + 2 := ⟨N / 4, by omega⟩
    by_cases hm : m ≤ 211
    · exact notMem_six_NpDPos_mod4_eq_two_le_846_iff hm
    · have hle6 : repCount (4 * m + 2) ≤ 6 :=
        repCount_le_six_of_mod4_eq_two_of_ge_850 (by omega) (by omega)
      have hmem : 4 * m + 2 ∈ boundedSumset 6 NpDPos :=
        (repCount_le_iff_mem_boundedSumset heven 6).mp hle6
      simp only [hmem, not_true_eq_false, false_iff, not_or, mem_exceptionalSetSeven_iff]
      omega

/-- For every positive even integer `N`, `repCount N = 7` if and only if
`N ∈ {34, 44, 98, 154, 198, 202, 206, 838, 842, 846}`. -/
theorem repCount_eq_seven_iff {N : ℕ} (heven : Even N) (hpos : 0 < N) :
    repCount N = 7 ↔ N ∈ exceptionalSetSeven := by
  constructor
  · intro h7
    have hgt : 6 < repCount N := by omega
    rcases (six_lt_repCount_iff heven hpos).mp hgt with rfl | hmem
    · have h8 := repCount_46
      omega
    · exact hmem
  · intro hmem
    have hle7 : repCount N ≤ 7 := repCount_le (mem_seven_NpDPos_of_mem_exceptionalSetSeven hmem)
    have hgt6 : 6 < repCount N := (six_lt_repCount_iff heven hpos).mpr (Or.inr hmem)
    omega

/-- Every positive even integer other than `46` and the ten elements of `exceptionalSetSeven`
satisfies `repCount N ≤ 6`. -/
theorem repCount_le_six_of_not_exceptional {N : ℕ} (heven : Even N) (hpos : 0 < N)
    (h46 : N ≠ 46) (h7 : N ∉ exceptionalSetSeven) : repCount N ≤ 6 := by
  by_contra hgt
  have hlt : 6 < repCount N := by omega
  rcases (six_lt_repCount_iff heven hpos).mp hlt with rfl | hmem
  · exact h46 rfl
  · exact h7 hmem

/-! ### 5. Eventual Threshold, Order Eight, and Headline Classification -/

/-- `848` is the least even integer `T` such that every even integer `N ≥ T` is a sum of at most
six primitive Dyck numbers. -/
theorem threshold_848 :
    IsLeast {T : ℕ | Even T ∧ ∀ N : ℕ, Even N → T ≤ N → N ∈ 6 • NpD} 848 := by
  refine ⟨⟨⟨424, rfl⟩, fun N heven hge ↦ ?_⟩, ?_⟩
  · rw [← repCount_le_iff_mem_nsmul_NpD heven 6]
    exact repCount_le_six_of_even_ge_848 heven hge
  · rintro T ⟨hTeven, hT⟩
    by_contra hlt
    have hle : T ≤ 846 := by
      obtain ⟨k, rfl⟩ := hTeven
      omega
    have h846_mem : 846 ∈ 6 • NpD := hT 846 ⟨423, rfl⟩ hle
    have h846_le : repCount 846 ≤ 6 :=
      (repCount_le_iff_mem_nsmul_NpD ⟨423, rfl⟩ 6).mpr h846_mem
    have h846_eq : repCount 846 = 7 :=
      (repCount_eq_seven_iff ⟨423, rfl⟩ (by decide)).mpr
        (mem_exceptionalSetSeven_iff.mpr (by decide))
    omega

/-- `848` is the least even integer `T` such that every positive even integer `N ≥ T` satisfies
`repCount N ≤ 6`. -/
theorem threshold_848_repCount :
    IsLeast {T : ℕ | Even T ∧ ∀ N : ℕ, Even N → 0 < N → T ≤ N → repCount N ≤ 6} 848 := by
  refine ⟨⟨⟨424, rfl⟩, fun N heven _ hge ↦ repCount_le_six_of_even_ge_848 heven hge⟩, ?_⟩
  rintro T ⟨hTeven, hT⟩
  by_contra hlt
  have hle : T ≤ 846 := by
    obtain ⟨k, rfl⟩ := hTeven
    omega
  have h846_le : repCount 846 ≤ 6 := hT 846 ⟨423, rfl⟩ (by decide) hle
  have h846_eq : repCount 846 = 7 :=
    (repCount_eq_seven_iff ⟨423, rfl⟩ (by decide)).mpr (mem_exceptionalSetSeven_iff.mpr (by decide))
  omega

/-- Complete classification of values of `r(N)` exceeding `6` and sharp eventual threshold `848`. -/
theorem classification :
    repCount 46 = 8 ∧
    (∀ N : ℕ, Even N → 0 < N → (repCount N = 7 ↔ N ∈ exceptionalSetSeven)) ∧
    (∀ N : ℕ, Even N → 0 < N → N ≠ 46 → N ∉ exceptionalSetSeven → repCount N ≤ 6) ∧
    IsLeast {T : ℕ | Even T ∧ ∀ N : ℕ, Even N → T ≤ N → N ∈ 6 • NpD} 848 :=
  ⟨repCount_46, fun _ heven hpos ↦ repCount_eq_seven_iff heven hpos,
   fun _ heven hpos h46 h7 ↦ repCount_le_six_of_not_exceptional heven hpos h46 h7,
   threshold_848⟩

/-- Every nonnegative even integer is a sum of at most eight elements of `NpD`. -/
theorem every_even_mem_eight_NpD {N : ℕ} (heven : Even N) : N ∈ 8 • NpD := by
  rw [← repCount_le_iff_mem_nsmul_NpD heven 8]
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have h0 : repCount 0 ≤ 0 := repCount_le (by simp)
    omega
  · by_cases h46 : N = 46
    · subst h46
      rw [repCount_46]
    · by_cases h7 : N ∈ exceptionalSetSeven
      · rw [(repCount_eq_seven_iff heven hpos).mpr h7]
        decide
      · exact (repCount_le_six_of_not_exceptional heven hpos h46 h7).trans (by decide)

/-- `46` is the unique nonnegative even integer that is not a sum of at most seven elements of
`NpD`. -/
theorem notMem_seven_NpD_iff_eq_46 {N : ℕ} (heven : Even N) : N ∉ 7 • NpD ↔ N = 46 := by
  rw [← repCount_le_iff_mem_nsmul_NpD heven 7]
  constructor
  · intro hnot
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · have h0 : repCount 0 ≤ 0 := repCount_le (by simp)
      omega
    · have hgt6 : 6 < repCount N := by omega
      rcases (six_lt_repCount_iff heven hpos).mp hgt6 with rfl | h7
      · rfl
      · have heq7 := (repCount_eq_seven_iff heven hpos).mpr h7
        omega
  · rintro rfl
    rw [repCount_46]
    decide

/-- Every nonnegative even integer is a sum of at most eight elements of `NpD`, and `46` is the
unique even integer not representable by at most seven. -/
theorem cor_eight :
    (∀ N : ℕ, Even N → N ∈ 8 • NpD) ∧ ∀ N : ℕ, Even N → (N ∉ 7 • NpD ↔ N = 46) :=
  ⟨fun _ heven ↦ every_even_mem_eight_NpD heven, fun _ heven ↦ notMem_seven_NpD_iff_eq_46 heven⟩

/-- `NpD` is a relative additive basis of exact order `8` for `evenNatSet = 2ℕ₀`. -/
theorem NpD_exact_relative_order_eight : IsExactRelativeAddBasisOfOrder NpD evenNatSet 8 := by
  rw [isExactRelativeAddBasisOfOrder_succ_iff,
    isRelativeAddBasisOfOrder_iff_nsmul_of_zero_mem zero_mem_NpD,
    isRelativeAddBasisOfOrder_iff_nsmul_of_zero_mem zero_mem_NpD]
  refine ⟨⟨NpD_subset_evenNatSet, fun N hN ↦ every_even_mem_eight_NpD (mem_evenNatSet_iff.mp hN)⟩,
    fun h7 ↦ ?_⟩
  have h46_mem : 46 ∈ 7 • NpD := h7.2 (mem_evenNatSet_iff.mpr ⟨23, rfl⟩)
  exact ((notMem_seven_NpD_iff_eq_46 ⟨23, rfl⟩).mpr rfl) h46_mem

end Papers.arxiv_2607_23521
