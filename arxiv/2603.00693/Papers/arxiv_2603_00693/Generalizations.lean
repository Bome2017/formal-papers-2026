module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Rectangular
public import Papers.arxiv_2603_00693.OrderedPartitionChain
public import Mathlib.Data.Fintype.Perm

/-!
# `(m, n)`-Fubini Rankings and `b`-Fubini Rankings

This module formalizes Sections 5.1 and 5.2 (`arXiv:2603.00693v1`, L1294–L1309):
1. `(m, n)`-Fubini rankings (`Papers.arxiv_2603_00693.IsMNFubiniRanking`,
   `Papers.arxiv_2603_00693.mnFubiniRankings`), proved to embed into canonical rectangular
   parking functions (`Combinatorics.IsRectParkingFunction`,
   `Combinatorics.rectParkingFunctions`) from
   `PaperLib.Combinatorics.ParkingFunction.Rectangular`, with `m = n` specialization to
   `IsFubiniRanking` and separating witnesses at `m = 4, n = 3`;
2. `b`-Fubini rankings (`Papers.arxiv_2603_00693.IsBFubiniRanking`,
   `Papers.arxiv_2603_00693.bFubiniRankings`), antitonicity in `b`, `b ≤ 1` and `n ≤ b`
   specializations, and `n = 3, b = 2` verification.

## Main declarations

- `Papers.arxiv_2603_00693.mnPrefCount`, `Papers.arxiv_2603_00693.IsMNFubiniRanking`,
  `Papers.arxiv_2603_00693.mnFubiniRankings`,
  `Papers.arxiv_2603_00693.isRectParkingFunction_of_isMNFubiniRanking`,
  `Papers.arxiv_2603_00693.mnFubiniRankings_subset_rectParkingFunctions`,
  `Papers.arxiv_2603_00693.isMNFubiniRanking_self_iff`,
  `Papers.arxiv_2603_00693.mnFubini_witness_4_3`: `(m, n)`-Fubini rankings and their inclusion
  into rectangular parking functions.
- `Papers.arxiv_2603_00693.IsBFubiniRanking`, `Papers.arxiv_2603_00693.bFubiniRankings`,
  `Papers.arxiv_2603_00693.bFubiniRankings_le_one`,
  `Papers.arxiv_2603_00693.card_bFubiniRankings_of_le`,
  `Papers.arxiv_2603_00693.bFubiniRankings_witness_fin3_2`: `b`-Fubini rankings and boundary
  cases.

## Source correspondence

- `Final.tex` (Section 5, `arXiv:2603.00693v1`):
  - Section 5.1 (L1297–L1303): `IsMNFubiniRanking`, `mnFubiniRankings`,
    `isRectParkingFunction_of_isMNFubiniRanking`, `mnFubiniRankings_subset_rectParkingFunctions`.
  - Section 5.2 (L1304–L1309): `IsBFubiniRanking`, `bFubiniRankings`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### `(m, n)`-Fubini rankings and rectangular parking functions (`Section 5.1`) -/

/-- Number of competitors (or cars) in `α : Fin n → Fin m` preferring rank (or spot) `j`. -/
def mnPrefCount {m n : ℕ} (α : Fin n → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ α i = j).card

/-- Definitional unfolding of `mnPrefCount`. -/
theorem mnPrefCount_def {m n : ℕ} (α : Fin n → Fin m) (j : Fin m) :
    mnPrefCount α j = (Finset.univ.filter fun i : Fin n ↦ α i = j).card :=
  rfl

/-- `mnPrefCount` is invariant under permuting the domain `Fin n`. -/
@[simp, grind =]
theorem mnPrefCount_comp_perm {m n : ℕ} (α : Fin n → Fin m) (σ : Equiv.Perm (Fin n))
    (j : Fin m) : mnPrefCount (α ∘ σ) j = mnPrefCount α j := by
  simp only [mnPrefCount_def]
  exact Finset.card_equiv σ fun i ↦ by simp

/-- On square tuples `Fin n → Fin n`, `mnPrefCount` agrees with `Combinatorics.prefCount`. -/
@[simp, grind =]
theorem mnPrefCount_self_eq {n : ℕ} (α : Fin n → Fin n) (j : Fin n) :
    mnPrefCount α j = prefCount α j := by
  rw [mnPrefCount_def, prefCount_def]

/-- The counts `mnPrefCount α j` sum to `n`. -/
@[simp]
theorem sum_mnPrefCount {m n : ℕ} (α : Fin n → Fin m) : ∑ j : Fin m, mnPrefCount α j = n := by
  simp only [mnPrefCount_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private lemma sum_mnPrefCount_gt {m n : ℕ} (α : Fin n → Fin m) (j₀ : Fin m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j₀ < j), mnPrefCount α j =
      (Finset.univ.filter fun i : Fin n ↦ j₀ < α i).card := by
  simp only [mnPrefCount_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- A tuple `α : Fin n → Fin m` is an *`(m, n)`-Fubini ranking* (`n ≤ m`) if whenever
`k = mnPrefCount α j > 0` competitors tie at rank `j`, the subsequent `k - 1` ranks
`j + 1, …, j + k - 1` do not appear and fit within `{0, …, m - 1}` (`j + k ≤ m`). -/
def IsMNFubiniRanking {m n : ℕ} (α : Fin n → Fin m) : Prop :=
  n ≤ m ∧ ∀ j : Fin m, 0 < mnPrefCount α j →
    (j : ℕ) + mnPrefCount α j ≤ m ∧
      ∀ k : Fin m, j < k → (k : ℕ) < (j : ℕ) + mnPrefCount α j → mnPrefCount α k = 0

/-- Definitional unfolding of `IsMNFubiniRanking`. -/
theorem isMNFubiniRanking_def {m n : ℕ} (α : Fin n → Fin m) :
    IsMNFubiniRanking α =
      (n ≤ m ∧ ∀ j : Fin m, 0 < mnPrefCount α j →
        (j : ℕ) + mnPrefCount α j ≤ m ∧
          ∀ k : Fin m, j < k → (k : ℕ) < (j : ℕ) + mnPrefCount α j → mnPrefCount α k = 0) :=
  rfl

/-- Logical equivalence unfolding `IsMNFubiniRanking`. -/
theorem isMNFubiniRanking_iff {m n : ℕ} {α : Fin n → Fin m} :
    IsMNFubiniRanking α ↔
      n ≤ m ∧ ∀ j : Fin m, 0 < mnPrefCount α j →
        (j : ℕ) + mnPrefCount α j ≤ m ∧
          ∀ k : Fin m, j < k → (k : ℕ) < (j : ℕ) + mnPrefCount α j → mnPrefCount α k = 0 :=
  Iff.rfl

/-- Decidability instance for `IsMNFubiniRanking`. -/
instance instDecidableIsMNFubiniRanking {m n : ℕ} (α : Fin n → Fin m) :
    Decidable (IsMNFubiniRanking α) :=
  decidable_of_iff' _ isMNFubiniRanking_iff

/-- `(m, n)`-Fubini rankings are invariant under permuting the competitors. -/
@[simp, grind =]
theorem isMNFubiniRanking_comp_equiv {m n : ℕ} (α : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    IsMNFubiniRanking (α ∘ σ) ↔ IsMNFubiniRanking α := by
  simp only [isMNFubiniRanking_iff, mnPrefCount_comp_perm]

private lemma mnPrefCount_disjoint_Ico {m n : ℕ} {α : Fin n → Fin m} (hα : IsMNFubiniRanking α)
    {j₁ j₂ : Fin m} (hj₁ : 0 < mnPrefCount α j₁) (hj₂ : 0 < mnPrefCount α j₂) (hne : j₁ ≠ j₂) :
    Disjoint (Finset.Ico j₁.1 (j₁.1 + mnPrefCount α j₁))
      (Finset.Ico j₂.1 (j₂.1 + mnPrefCount α j₂)) := by
  have haux : ∀ a b : Fin m, 0 < mnPrefCount α a → 0 < mnPrefCount α b → a < b →
      a.1 + mnPrefCount α a ≤ b.1 := by
    intro a b ha hb hab
    by_contra hnot
    have hlt : b.1 < a.1 + mnPrefCount α a := lt_of_not_ge hnot
    have hz := (hα.2 a ha).2 b hab hlt
    omega
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := haux j₁ j₂ hj₁ hj₂ hlt
    omega
  · have := haux j₂ j₁ hj₂ hj₁ hgt
    omega

/-- Every `(m, n)`-Fubini ranking (`n` cars, `m` spots) is a rectangular `(n, m)`-parking function
(`Combinatorics.IsRectParkingFunction`). -/
theorem isRectParkingFunction_of_isMNFubiniRanking {m n : ℕ} {α : Fin n → Fin m}
    (hα : IsMNFubiniRanking α) : IsRectParkingFunction α := by
  rw [isRectParkingFunction_iff_card_gt_le]
  refine ⟨hα.1, fun j₀ ↦ ?_⟩
  let active : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j₀ < j ∧ 0 < mnPrefCount α j
  have hsum_active : (Finset.univ.filter fun i : Fin n ↦ j₀ < α i).card =
      ∑ j ∈ active, mnPrefCount α j := by
    rw [← sum_mnPrefCount_gt α j₀]
    symm
    refine Finset.sum_subset
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
      fun j hj hnot ↦ ?_
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj hnot
    have hle0 : ¬ 0 < mnPrefCount α j := hnot hj
    omega
  let blk : Fin m → Finset ℕ := fun j ↦ Finset.Ico j.1 (j.1 + mnPrefCount α j)
  have hpw : (active : Set (Fin m)).PairwiseDisjoint blk := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact mnPrefCount_disjoint_Ico hα (Finset.mem_filter.mp hj₁).2.2
      (Finset.mem_filter.mp hj₂).2.2 hne
  have hsum_card : ∑ j ∈ active, mnPrefCount α j = (active.biUnion blk).card := by
    rw [Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [blk]
  have hsub_ico : active.biUnion blk ⊆ Finset.Ico (j₀.1 + 1) m := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj_mem := Finset.mem_filter.mp hj
    have hbound := (hα.2 j hj_mem.2.2).1
    have hjlt : j₀.1 < j.1 := hj_mem.2.1
    simp only [blk, Finset.mem_Ico] at hxj ⊢
    exact ⟨by omega, lt_of_lt_of_le hxj.2 hbound⟩
  have hle_ico := Finset.card_le_card hsub_ico
  rw [Nat.card_Ico] at hle_ico
  have hj₀_lt := j₀.isLt
  omega

/-- When `m = n`, `(n, n)`-Fubini rankings coincide with classical Fubini rankings
(`IsFubiniRanking`). -/
theorem isMNFubiniRanking_self_iff {n : ℕ} (α : Fin n → Fin n) :
    IsMNFubiniRanking α ↔ IsFubiniRanking α := by
  constructor
  · intro hα
    let active : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 0 < mnPrefCount α j
    let blk : Fin n → Finset ℕ := fun j ↦ Finset.Ico j.1 (j.1 + mnPrefCount α j)
    have hpw : (active : Set (Fin n)).PairwiseDisjoint blk := by
      intro j₁ hj₁ j₂ hj₂ hne
      exact mnPrefCount_disjoint_Ico hα (Finset.mem_filter.mp hj₁).2
        (Finset.mem_filter.mp hj₂).2 hne
    have hsub_range : active.biUnion blk ⊆ Finset.range n := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      have hbound := (hα.2 j (Finset.mem_filter.mp hj).2).1
      simp only [blk, Finset.mem_Ico, Finset.mem_range] at hxj ⊢
      omega
    have hsum_active : ∑ j ∈ active, mnPrefCount α j = n := by
      calc ∑ j ∈ active, mnPrefCount α j
          = ∑ j : Fin n, mnPrefCount α j := by
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
            simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            omega
        _ = n := sum_mnPrefCount α
    have hcard_bi : (active.biUnion blk).card = n := by
      rw [Finset.card_biUnion hpw]
      have hcongr : ∑ j ∈ active, (blk j).card = ∑ j ∈ active, mnPrefCount α j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [blk]
      rw [hcongr, hsum_active]
    have hbi_eq : active.biUnion blk = Finset.range n :=
      Finset.eq_of_subset_of_card_le hsub_range (by rw [hcard_bi, Finset.card_range])
    rw [isFubiniRanking_iff]
    refine ⟨fun hn ↦ ?_, fun j hj ↦ ?_⟩
    · have h0 : (0 : ℕ) ∈ active.biUnion blk := hbi_eq ▸ Finset.mem_range.mpr hn
      rcases Finset.mem_biUnion.mp h0 with ⟨j, hj, h0j⟩
      simp only [blk, Finset.mem_Ico, Nat.le_zero] at h0j
      have hj0 : j = ⟨0, hn⟩ := Fin.ext h0j.1
      rw [← mnPrefCount_self_eq, ← hj0]
      exact (Finset.mem_filter.mp hj).2
    · rw [← mnPrefCount_self_eq] at hj ⊢
      refine ⟨fun k hjk hk_lt ↦ by rw [← mnPrefCount_self_eq]; exact (hα.2 j hj).2 k hjk hk_lt,
        fun ⟨i, hi⟩ ↦ ?_⟩
      have hai_pos : 0 < mnPrefCount α (α i) := by
        rw [mnPrefCount_def]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hq_le : j.1 + mnPrefCount α j ≤ (α i).1 := by
        by_contra hnot
        have hlt : (α i).1 < j.1 + mnPrefCount α j := lt_of_not_ge hnot
        have hz := (hα.2 j hj).2 (α i) hi hlt
        omega
      have hq_lt : j.1 + mnPrefCount α j < n := lt_of_le_of_lt hq_le (α i).isLt
      have hq_mem : j.1 + mnPrefCount α j ∈ active.biUnion blk :=
        hbi_eq ▸ Finset.mem_range.mpr hq_lt
      rcases Finset.mem_biUnion.mp hq_mem with ⟨j', hj', hq_blk⟩
      have hj'_pos : 0 < mnPrefCount α j' := (Finset.mem_filter.mp hj').2
      simp only [blk, Finset.mem_Ico] at hq_blk
      have hj'_eq : j' = ⟨j.1 + mnPrefCount α j, hq_lt⟩ := by
        apply Fin.ext
        dsimp only
        rcases lt_trichotomy j j' with hlt | rfl | hgt
        · have hdisj : j.1 + mnPrefCount α j ≤ j'.1 := by
            by_contra hnot
            have hz := (hα.2 j hj).2 j' hlt (lt_of_not_ge hnot)
            omega
          omega
        · exfalso; omega
        · have hdisj : j'.1 + mnPrefCount α j' ≤ j.1 := by
            by_contra hnot
            have hz := (hα.2 j' hj'_pos).2 j hgt (lt_of_not_ge hnot)
            omega
          omega
      refine ⟨hq_lt, ?_⟩
      rw [← mnPrefCount_self_eq, ← hj'_eq]
      exact hj'_pos
  · intro hα
    refine ⟨le_rfl, fun j hj ↦ ?_⟩
    rw [mnPrefCount_self_eq] at hj
    obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp (by simpa [prefCount_def] using hj)
    have hi_eq : α i = j := (Finset.mem_filter.mp hi_mem).2
    have hlt_card : (j : ℕ) = (Finset.univ.filter fun c : Fin n ↦ α c < j).card := by
      simpa [hi_eq] using (isFubiniRanking_iff_eq_card_lt α).mp hα i
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin n ↦ α c < j)
        (Finset.univ.filter fun c : Fin n ↦ α c = j) := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact lt_irrefl j ((Finset.mem_filter.mp hc₂).2 ▸ (Finset.mem_filter.mp hc₁).2)
    have hsum : (Finset.univ.filter fun c : Fin n ↦ α c < j).card +
        (Finset.univ.filter fun c : Fin n ↦ α c = j).card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    refine ⟨?_, fun k hjk hk_lt ↦ ?_⟩
    · rw [mnPrefCount_self_eq, prefCount_def]
      omega
    · rw [mnPrefCount_self_eq] at hk_lt ⊢
      exact ((isFubiniRanking_iff.mp hα).2 j hj).1 k hjk hk_lt

/-- The finset of `(m, n)`-Fubini rankings (`n` cars, `m` spots). -/
def mnFubiniRankings (m n : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter IsMNFubiniRanking

/-- Definitional unfolding of `mnFubiniRankings`. -/
theorem mnFubiniRankings_def (m n : ℕ) :
    mnFubiniRankings m n = Finset.univ.filter IsMNFubiniRanking :=
  rfl

/-- Membership characterization for `mnFubiniRankings`. -/
@[simp, grind =]
theorem mem_mnFubiniRankings {m n : ℕ} {α : Fin n → Fin m} :
    α ∈ mnFubiniRankings m n ↔ IsMNFubiniRanking α := by
  simp [mnFubiniRankings_def]

/-- Inclusion of `(m, n)`-Fubini rankings into rectangular `(n, m)`-parking functions. -/
theorem mnFubiniRankings_subset_rectParkingFunctions (m n : ℕ) :
    mnFubiniRankings m n ⊆ rectParkingFunctions n m := by
  intro α hα
  exact mem_rectParkingFunctions.mpr
    (isRectParkingFunction_of_isMNFubiniRanking (mem_mnFubiniRankings.mp hα))

/-- Section 5.1 concrete witnesses on `m = 4, n = 3`:
`(2, 2, 4)` (`![1, 1, 3]`) is a `(4, 3)`-Fubini ranking and rectangular `(3, 4)`-parking function;
`(1, 1, 2)` (`![0, 0, 1]`) is a rectangular `(3, 4)`-parking function that is not a `(4, 3)`-Fubini
ranking; `(3, 3, 3)` (`![2, 2, 2]`) is neither; and `mnFubiniRankings 4 3` is a proper subset of
`rectParkingFunctions 3 4` with exact sizes `44 < 50`. -/
theorem mnFubini_witness_4_3 :
    IsMNFubiniRanking (![1, 1, 3] : Fin 3 → Fin 4) ∧
      IsRectParkingFunction (![1, 1, 3] : Fin 3 → Fin 4) ∧
      IsRectParkingFunction (![0, 0, 1] : Fin 3 → Fin 4) ∧
      ¬ IsMNFubiniRanking (![0, 0, 1] : Fin 3 → Fin 4) ∧
      ¬ IsRectParkingFunction (![2, 2, 2] : Fin 3 → Fin 4) ∧
      ¬ IsMNFubiniRanking (![2, 2, 2] : Fin 3 → Fin 4) ∧
      (mnFubiniRankings 4 3).card = 44 ∧
      (rectParkingFunctions 3 4).card = 50 ∧
      mnFubiniRankings 4 3 ⊂ rectParkingFunctions 3 4 := by
  have hrect_113 : IsRectParkingFunction (![1, 1, 3] : Fin 3 → Fin 4) :=
    isRectParkingFunction_iff_card_gt_le.mpr ⟨by decide, fun j ↦ by fin_cases j <;> decide⟩
  have hrect_001 : IsRectParkingFunction (![0, 0, 1] : Fin 3 → Fin 4) :=
    isRectParkingFunction_iff_card_gt_le.mpr ⟨by decide, fun j ↦ by fin_cases j <;> decide⟩
  have hnot_222 : ¬ IsRectParkingFunction (![2, 2, 2] : Fin 3 → Fin 4) := fun h ↦ by
    have hj := (isRectParkingFunction_iff_card_gt_le.mp h).2 ⟨1, by decide⟩
    revert hj
    decide
  have hcard50 : (rectParkingFunctions 3 4).card = 50 := by
    rw [card_rectParkingFunctions (by decide)]
    decide
  refine ⟨by decide, hrect_113, hrect_001, by decide, hnot_222, by decide, by decide, hcard50,
    Finset.ssubset_iff_of_subset (mnFubiniRankings_subset_rectParkingFunctions 4 3) |>.mpr
      ⟨![0, 0, 1], mem_rectParkingFunctions.mpr hrect_001, by decide⟩⟩

/-! ### `b`-Fubini rankings (`Section 5.2`) -/

/-- A Fubini ranking `α : Fin n → Fin n` is a *`b`-Fubini ranking* if the first `b` competitors
`{i : Fin n | i.1 < b}` receive pairwise distinct ranks. -/
def IsBFubiniRanking {n : ℕ} (b : ℕ) (α : Fin n → Fin n) : Prop :=
  IsFubiniRanking α ∧ ∀ i j : Fin n, i.1 < b → j.1 < b → α i = α j → i = j

/-- Definitional unfolding of `IsBFubiniRanking`. -/
theorem isBFubiniRanking_def {n : ℕ} (b : ℕ) (α : Fin n → Fin n) :
    IsBFubiniRanking b α =
      (IsFubiniRanking α ∧ ∀ i j : Fin n, i.1 < b → j.1 < b → α i = α j → i = j) :=
  rfl

/-- Logical equivalence unfolding `IsBFubiniRanking`. -/
theorem isBFubiniRanking_iff {n : ℕ} {b : ℕ} {α : Fin n → Fin n} :
    IsBFubiniRanking b α ↔
      IsFubiniRanking α ∧ ∀ i j : Fin n, i.1 < b → j.1 < b → α i = α j → i = j :=
  Iff.rfl

/-- Decidability instance for `IsBFubiniRanking`. -/
instance instDecidableIsBFubiniRanking {n : ℕ} (b : ℕ) (α : Fin n → Fin n) :
    Decidable (IsBFubiniRanking b α) :=
  decidable_of_iff' _ isBFubiniRanking_iff

/-- The finset of `b`-Fubini rankings with `n` competitors. -/
def bFubiniRankings (n b : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (IsBFubiniRanking b)

/-- Definitional unfolding of `bFubiniRankings`. -/
theorem bFubiniRankings_def (n b : ℕ) :
    bFubiniRankings n b = Finset.univ.filter (IsBFubiniRanking b) :=
  rfl

/-- Membership characterization for `bFubiniRankings`. -/
@[simp, grind =]
theorem mem_bFubiniRankings {n b : ℕ} {α : Fin n → Fin n} :
    α ∈ bFubiniRankings n b ↔ IsBFubiniRanking b α := by
  simp [bFubiniRankings_def]

/-- Inclusion of `b`-Fubini rankings into all Fubini rankings. -/
theorem bFubiniRankings_subset_fubiniRankings (n b : ℕ) :
    bFubiniRankings n b ⊆ fubiniRankings n := by
  intro α hα
  exact mem_fubiniRankings.mpr (mem_bFubiniRankings.mp hα).1

/-- Antitonicity of `bFubiniRankings` in `b`:
`b₁ ≤ b₂ → bFubiniRankings n b₂ ⊆ bFubiniRankings n b₁`. -/
theorem bFubiniRankings_anti (n : ℕ) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    bFubiniRankings n b₂ ⊆ bFubiniRankings n b₁ := by
  intro α hα
  obtain ⟨hFub, hinj⟩ := mem_bFubiniRankings.mp hα
  exact mem_bFubiniRankings.mpr
    ⟨hFub, fun i j hi hj heq ↦ hinj i j (hi.trans_le hb) (hj.trans_le hb) heq⟩

/-- When `b ≤ 1`, every Fubini ranking is a `b`-Fubini ranking. -/
theorem bFubiniRankings_le_one {n b : ℕ} (hb : b ≤ 1) :
    bFubiniRankings n b = fubiniRankings n := by
  ext α
  simp only [mem_bFubiniRankings, isBFubiniRanking_iff, mem_fubiniRankings, and_iff_left_iff_imp]
  intro _ i j hi hj _
  exact Fin.ext (by omega)

/-- When `n ≤ b`, the `b`-Fubini rankings of length `n` are precisely the permutations of
`Fin n`. -/
theorem bFubiniRankings_of_le {n b : ℕ} (hn : n ≤ b) :
    bFubiniRankings n b = Finset.univ.filter fun α : Fin n → Fin n ↦
      ∃ π : Equiv.Perm (Fin n), α = π := by
  ext α
  simp only [mem_bFubiniRankings, isBFubiniRanking_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, hinj⟩
    have hinj' : Function.Injective α := fun i j heq ↦ hinj i j (i.isLt.trans_le hn)
      (j.isLt.trans_le hn) heq
    exact ⟨Equiv.ofBijective α (Finite.injective_iff_bijective.mp hinj'), rfl⟩
  · rintro ⟨π, rfl⟩
    exact ⟨isFubiniRanking_of_perm π, fun i j _ _ heq ↦ π.injective heq⟩

/-- When `n ≤ b`, there are exactly `n!` `b`-Fubini rankings of length `n`. -/
theorem card_bFubiniRankings_of_le {n b : ℕ} (hn : n ≤ b) :
    (bFubiniRankings n b).card = n.factorial := by
  rw [bFubiniRankings_of_le hn]
  have hcard : n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij (fun α hα ↦
      Classical.choose (Finset.mem_filter.mp hα).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun α₁ hα₁ α₂ hα₂ heq ↦ by
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hα₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hα₂).2
      rw [h1, h2, heq])
    (fun π _ ↦ ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩, by
      have hspec := Classical.choose_spec
        (⟨π, rfl⟩ : ∃ σ : Equiv.Perm (Fin n), (π : Fin n → Fin n) = σ)
      ext x : 1
      exact (congrFun hspec x).symm⟩)

/-- Section 5.2 witness at `n = 3, b = 2`: `|(bFubiniRankings 3 2)| = 10`, strictly between
`6` permutations and `13` Fubini rankings. -/
theorem bFubiniRankings_witness_fin3_2 :
    (bFubiniRankings 3 2).card = 10 ∧
      ![0, 1, 1] ∈ bFubiniRankings 3 2 ∧
      ![0, 0, 2] ∉ bFubiniRankings 3 2 :=
  ⟨by decide, by decide, by decide⟩

end Papers.arxiv_2603_00693
