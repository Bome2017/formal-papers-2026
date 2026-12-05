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

public import Papers.arxiv_2603_00693.OutcomeProductFormula

import Mathlib.Data.Fintype.Perm

/-!
# Definitions and Structural Properties of `ℓ`-Interval and Unit Fubini Rankings

This module introduces `ℓ`-interval Fubini rankings
(`Papers.arxiv_2603_00693.IsIntervalFubiniRanking`) and unit Fubini rankings
(`Papers.arxiv_2603_00693.IsUnitFubiniRanking`) from Sections 1, 3, and 4 of
`arXiv:2603.00693v1`, proves permutation invariance, monotonicity in `ℓ`, the `ℓ = 0` bijection
with permutations, stabilization for `ℓ ≥ n - 1`, and the tie-block characterization, and
verifies the small-parameter witnesses `(1, 1, 1, 4, 5)` and `|UFR_3| = 12`.

## Main declarations

- `Papers.arxiv_2603_00693.IsIntervalFubiniRanking`,
  `Papers.arxiv_2603_00693.intervalFubiniRankings`: predicate and finset `FR_n(ℓ)` of
  `ℓ`-interval Fubini rankings of length `n`.
- `Papers.arxiv_2603_00693.isIntervalFubiniRanking_mono`,
  `Papers.arxiv_2603_00693.isIntervalFubiniRanking_zero_iff`,
  `Papers.arxiv_2603_00693.card_intervalFubiniRankings_zero`,
  `Papers.arxiv_2603_00693.intervalFubiniRankings_of_sub_one_le`,
  `Papers.arxiv_2603_00693.isIntervalFubiniRanking_iff_block_card_le`: containment in `ℓ`,
  `ℓ = 0` specialization (`n!`), `ℓ ≥ n - 1` stabilization, and block-size characterization.
- `Papers.arxiv_2603_00693.IsUnitFubiniRanking`,
  `Papers.arxiv_2603_00693.unitFubiniRankings`: unit Fubini rankings (`ℓ = 1`, `UFR_n`).
- `Papers.arxiv_2603_00693.intervalFubiniRankings_witness_11145`,
  `Papers.arxiv_2603_00693.unitFubiniRankings_witness_fin3`: witnesses `(1, 1, 1, 4, 5)` and
  all `12` unit Fubini rankings of length `3`.

## Source correspondence

- `Final.tex` (Sections 1, 3, and 4, `arXiv:2603.00693v1`):
  - Section 1 (L257–L263) & Section 4 (L1075–L1083): `IsIntervalFubiniRanking`,
    `intervalFubiniRankings`, `intervalFubiniRankings_mono`,
    `card_intervalFubiniRankings_zero`, `intervalFubiniRankings_of_sub_one_le`,
    `intervalFubiniRankings_witness_11145`.
  - Section 3 (L976–L979, L1048–L1053): `IsUnitFubiniRanking`, `unitFubiniRankings`,
    `unitFubiniRankings_witness_fin3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### `ℓ`-interval and unit Fubini rankings -/

/-- A tuple `α : Fin n → Fin n` is an *`ℓ`-interval Fubini ranking* if it is a Fubini ranking
and at most `ℓ + 1` competitors tie at any single rank. -/
def IsIntervalFubiniRanking {n : ℕ} (α : Fin n → Fin n) (ℓ : ℕ) : Prop :=
  IsFubiniRanking α ∧ ∀ r : Fin n, prefCount α r ≤ ℓ + 1

/-- Definitional unfolding of `IsIntervalFubiniRanking`. -/
theorem isIntervalFubiniRanking_def {n : ℕ} (α : Fin n → Fin n) (ℓ : ℕ) :
    IsIntervalFubiniRanking α ℓ =
      (IsFubiniRanking α ∧ ∀ r : Fin n, prefCount α r ≤ ℓ + 1) :=
  rfl

/-- Logical equivalence unfolding `IsIntervalFubiniRanking`. -/
theorem isIntervalFubiniRanking_iff {n : ℕ} {α : Fin n → Fin n} {ℓ : ℕ} :
    IsIntervalFubiniRanking α ℓ ↔
      IsFubiniRanking α ∧ ∀ r : Fin n, prefCount α r ≤ ℓ + 1 :=
  Iff.rfl

/-- Decidability instance for `IsIntervalFubiniRanking`. -/
instance instDecidableIsIntervalFubiniRanking {n : ℕ} (α : Fin n → Fin n) (ℓ : ℕ) :
    Decidable (IsIntervalFubiniRanking α ℓ) :=
  decidable_of_iff' _ isIntervalFubiniRanking_iff

/-- `ℓ`-interval Fubini rankings are invariant under permuting the competitors. -/
@[simp, grind =]
theorem isIntervalFubiniRanking_comp_equiv {n : ℕ} (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n))
    (ℓ : ℕ) :
    IsIntervalFubiniRanking (α ∘ σ) ℓ ↔ IsIntervalFubiniRanking α ℓ := by
  simp only [isIntervalFubiniRanking_iff, isFubiniRanking_comp_equiv, prefCount_comp_perm]

/-- Monotonicity of `IsIntervalFubiniRanking` in the interval parameter `ℓ`. -/
theorem isIntervalFubiniRanking_mono {n : ℕ} {α : Fin n → Fin n} {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (hα : IsIntervalFubiniRanking α ℓ₁) :
    IsIntervalFubiniRanking α ℓ₂ :=
  ⟨hα.1, fun r ↦ (hα.2 r).trans (Nat.add_le_add_right hℓ 1)⟩

/-- `0`-interval Fubini rankings are precisely permutations of `Fin n`. -/
theorem isIntervalFubiniRanking_zero_iff {n : ℕ} (α : Fin n → Fin n) :
    IsIntervalFubiniRanking α 0 ↔ ∃ π : Equiv.Perm (Fin n), α = π := by
  constructor
  · rintro ⟨_, hle⟩
    have hinj : Function.Injective α := by
      intro i j hij
      by_contra hne
      have hcard : 2 ≤ prefCount α (α i) := by
        rw [prefCount_def]
        have hsub : ({i, j} : Finset (Fin n)) ⊆
            Finset.univ.filter fun c : Fin n ↦ α c = α i := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp hc]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
        exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
      have h1 := hle (α i)
      omega
    exact ⟨Equiv.ofBijective α (Finite.injective_iff_bijective.mp hinj), rfl⟩
  · rintro ⟨π, rfl⟩
    refine ⟨isFubiniRanking_of_perm π, fun r ↦ ?_⟩
    rw [prefCount_def]
    have hcard : (Finset.univ.filter fun c : Fin n ↦ π c = r) = {π.symm r} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by apply π.injective; simpa using h, fun h ↦ by simp [h]⟩
    rw [hcard, Finset.card_singleton]

/-- When `n - 1 ≤ ℓ`, every Fubini ranking of length `n` is an `ℓ`-interval Fubini ranking. -/
theorem isIntervalFubiniRanking_of_sub_one_le {n ℓ : ℕ} (hℓ : n - 1 ≤ ℓ) (α : Fin n → Fin n) :
    IsIntervalFubiniRanking α ℓ ↔ IsFubiniRanking α := by
  refine ⟨(·.1), fun hα ↦ ⟨hα, fun r ↦ ?_⟩⟩
  rw [prefCount_def]
  have hle : (Finset.univ.filter fun c : Fin n ↦ α c = r).card ≤ n := by
    simpa [Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun c : Fin n ↦ α c = r)
  omega

/-- Characterization of `IsIntervalFubiniRanking α ℓ` via block sizes of
`orderedPartitionOfFubini α`. -/
theorem isIntervalFubiniRanking_iff_block_card_le {n : ℕ} (α : Fin n → Fin n) (ℓ : ℕ) :
    IsIntervalFubiniRanking α ℓ ↔
      IsFubiniRanking α ∧ ∀ B ∈ orderedPartitionOfFubini α, B.card ≤ ℓ + 1 := by
  constructor
  · rintro ⟨hα, hle⟩
    refine ⟨hα, fun B hB ↦ ?_⟩
    rw [orderedPartitionOfFubini_def] at hB
    rcases List.mem_map.mp hB with ⟨r, _, rfl⟩
    simpa [prefCount_def] using hle r
  · rintro ⟨hα, hblk⟩
    refine ⟨hα, fun r ↦ ?_⟩
    by_cases hpos : 0 < prefCount α r
    · have hB : (Finset.univ.filter fun i : Fin n ↦ α i = r) ∈ orderedPartitionOfFubini α := by
        rw [orderedPartitionOfFubini_def]
        exact List.mem_map.mpr ⟨r, mem_distinctRanksList.mpr hpos, rfl⟩
      simpa [prefCount_def] using hblk _ hB
    · omega

/-- The finset `FR_n(ℓ)` of all `ℓ`-interval Fubini rankings of length `n`. -/
def intervalFubiniRankings (n ℓ : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun α ↦ IsIntervalFubiniRanking α ℓ

/-- Definitional unfolding of `intervalFubiniRankings`. -/
theorem intervalFubiniRankings_def (n ℓ : ℕ) :
    intervalFubiniRankings n ℓ = Finset.univ.filter fun α ↦ IsIntervalFubiniRanking α ℓ :=
  rfl

/-- Membership characterization for `intervalFubiniRankings`. -/
@[simp, grind =]
theorem mem_intervalFubiniRankings {n ℓ : ℕ} {α : Fin n → Fin n} :
    α ∈ intervalFubiniRankings n ℓ ↔ IsIntervalFubiniRanking α ℓ := by
  simp [intervalFubiniRankings_def]

/-- Inclusion of `FR_n(ℓ)` into `FR_n`. -/
theorem intervalFubiniRankings_subset_fubiniRankings (n ℓ : ℕ) :
    intervalFubiniRankings n ℓ ⊆ fubiniRankings n := by
  intro α hα
  exact mem_fubiniRankings.mpr (mem_intervalFubiniRankings.mp hα).1

/-- Nesting `FR_n(ℓ₁) ⊆ FR_n(ℓ₂)` whenever `ℓ₁ ≤ ℓ₂`. -/
theorem intervalFubiniRankings_mono (n : ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    intervalFubiniRankings n ℓ₁ ⊆ intervalFubiniRankings n ℓ₂ := by
  intro α hα
  exact mem_intervalFubiniRankings.mpr
    (isIntervalFubiniRanking_mono hℓ (mem_intervalFubiniRankings.mp hα))

/-- Cardinality of `FR_n(0)` equals `n!`. -/
theorem card_intervalFubiniRankings_zero (n : ℕ) :
    (intervalFubiniRankings n 0).card = n.factorial := by
  have hcard : n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij (fun α hα ↦
      Classical.choose ((isIntervalFubiniRanking_zero_iff α).mp
        (mem_intervalFubiniRankings.mp hα)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun α₁ hα₁ α₂ hα₂ heq ↦ by
      have h1 := Classical.choose_spec
        ((isIntervalFubiniRanking_zero_iff α₁).mp (mem_intervalFubiniRankings.mp hα₁))
      have h2 := Classical.choose_spec
        ((isIntervalFubiniRanking_zero_iff α₂).mp (mem_intervalFubiniRankings.mp hα₂))
      rw [h1, h2, heq])
    (fun π _ ↦ ⟨π, mem_intervalFubiniRankings.mpr
      ((isIntervalFubiniRanking_zero_iff π).mpr ⟨π, rfl⟩), by
      have hspec := Classical.choose_spec
        ((isIntervalFubiniRanking_zero_iff π).mp
          ((isIntervalFubiniRanking_zero_iff π).mpr ⟨π, rfl⟩))
      ext x : 1
      exact (congrFun hspec x).symm⟩)

/-- Stabilization: `FR_n(ℓ) = FR_n` whenever `n - 1 ≤ ℓ`. -/
theorem intervalFubiniRankings_of_sub_one_le {n ℓ : ℕ} (hℓ : n - 1 ≤ ℓ) :
    intervalFubiniRankings n ℓ = fubiniRankings n := by
  ext α
  simp [isIntervalFubiniRanking_of_sub_one_le hℓ]

/-- A *unit Fubini ranking* is a `1`-interval Fubini ranking: a Fubini ranking in which at most
two competitors tie at any single rank. -/
def IsUnitFubiniRanking {n : ℕ} (α : Fin n → Fin n) : Prop :=
  IsIntervalFubiniRanking α 1

/-- Definitional unfolding of `IsUnitFubiniRanking`. -/
theorem isUnitFubiniRanking_def {n : ℕ} (α : Fin n → Fin n) :
    IsUnitFubiniRanking α = IsIntervalFubiniRanking α 1 :=
  rfl

/-- Logical equivalence unfolding `IsUnitFubiniRanking`. -/
theorem isUnitFubiniRanking_iff {n : ℕ} {α : Fin n → Fin n} :
    IsUnitFubiniRanking α ↔ IsFubiniRanking α ∧ ∀ r : Fin n, prefCount α r ≤ 2 :=
  Iff.rfl

/-- Decidability instance for `IsUnitFubiniRanking`. -/
instance instDecidableIsUnitFubiniRanking {n : ℕ} (α : Fin n → Fin n) :
    Decidable (IsUnitFubiniRanking α) :=
  decidable_of_iff' _ isUnitFubiniRanking_iff

/-- Unit Fubini rankings are invariant under permuting the competitors. -/
@[simp, grind =]
theorem isUnitFubiniRanking_comp_equiv {n : ℕ} (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    IsUnitFubiniRanking (α ∘ σ) ↔ IsUnitFubiniRanking α :=
  isIntervalFubiniRanking_comp_equiv α σ 1

/-- The finset `UFR_n = FR_n(1)` of all unit Fubini rankings of length `n`. -/
def unitFubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  intervalFubiniRankings n 1

/-- Definitional unfolding of `unitFubiniRankings`. -/
theorem unitFubiniRankings_def (n : ℕ) :
    unitFubiniRankings n = intervalFubiniRankings n 1 :=
  rfl

/-- Membership characterization for `unitFubiniRankings`. -/
@[simp, grind =]
theorem mem_unitFubiniRankings {n : ℕ} {α : Fin n → Fin n} :
    α ∈ unitFubiniRankings n ↔ IsUnitFubiniRanking α := by
  simp [unitFubiniRankings_def, isUnitFubiniRanking_def]

/-- Inclusion of `UFR_n` into `FR_n`. -/
theorem unitFubiniRankings_subset_fubiniRankings (n : ℕ) :
    unitFubiniRankings n ⊆ fubiniRankings n :=
  intervalFubiniRankings_subset_fubiniRankings n 1

/-! ### Small-parameter witnesses (`(1, 1, 1, 4, 5)` and `UFR_3`) -/

/-- Section 1 & Section 3 witnesses (`arXiv:2603.00693v1`, L260, L978):
`(1, 1, 1, 4, 5)` (`![0, 0, 0, 3, 4]`) is an `ℓ`-interval Fubini ranking if and only if `2 ≤ ℓ`,
`(1, 1, 3)` is a unit Fubini ranking, and `(1, 1, 1)` is not. -/
theorem intervalFubiniRankings_witness_11145 :
    (∀ ℓ : ℕ, IsIntervalFubiniRanking (![0, 0, 0, 3, 4] : Fin 5 → Fin 5) ℓ ↔ 2 ≤ ℓ) ∧
      IsUnitFubiniRanking (![0, 0, 2] : Fin 3 → Fin 3) ∧
      ¬ IsUnitFubiniRanking (![0, 0, 0] : Fin 3 → Fin 3) := by
  refine ⟨fun ℓ ↦ ?_, by decide, by decide⟩
  let α : Fin 5 → Fin 5 := ![0, 0, 0, 3, 4]
  have hFub : IsFubiniRanking α := by decide
  have h0 : prefCount α 0 = 3 := by decide
  have hle : ∀ r : Fin 5, prefCount α r ≤ 3 := by decide
  constructor
  · intro h
    have h0' := h.2 0
    change prefCount α 0 ≤ ℓ + 1 at h0'
    rw [h0] at h0'
    omega
  · intro hℓ
    exact ⟨hFub, fun r ↦ (hle r).trans (by omega)⟩

/-- Section 3 example (`arXiv:2603.00693v1`, L1048–L1053): there are exactly `12` unit Fubini
rankings of length `3` (all `13` Fubini rankings except `(1, 1, 1)`). -/
theorem unitFubiniRankings_witness_fin3 :
    (unitFubiniRankings 3).card = 12 ∧
      unitFubiniRankings 3 =
        {![0, 0, 2], ![0, 2, 0], ![2, 0, 0],
         ![0, 1, 1], ![1, 0, 1], ![1, 1, 0],
         ![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} := by
  have heq : unitFubiniRankings 3 =
      {![0, 0, 2], ![0, 2, 0], ![2, 0, 0],
       ![0, 1, 1], ![1, 0, 1], ![1, 1, 0],
       ![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} := by
    ext α
    rw [mem_unitFubiniRankings]
    fin_cases α <;> decide
  exact ⟨by rw [heq]; decide, heq⟩

end Papers.arxiv_2603_00693
