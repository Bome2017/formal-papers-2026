module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Min Tang,
"Minimal asymptotic g-adic bases from arbitrary partitions", arXiv:2610.23152v1,
https://arxiv.org/abs/2610.23152v1. Original paper copyright (c) 2026 Min Tang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import PaperLib.NumberTheory.AsymptoticBasis.Radix

import PaperLib.NumberTheory.AsymptoticBasis.Gadic

/-!
# Sharpness of the Strict Base Inequality g > h for Partitioned g-Adic Bases

For `g = h = 3`, let `boundaryPart : Fin 3 → Set ℕ` be the `3`-partition of `ℕ` into infinite sets
defined by `boundaryPart 0 = {2m : m ∈ ℕ} ∪ {1}`, `boundaryPart 1 = {4m + 1 : m ≥ 1}`, and
`boundaryPart 2 = {4m + 3 : m ∈ ℕ}`. This partition satisfies `{0, 1} ⊆ boundaryPart 0` together
with the shift inclusions `boundaryPart 1 - 1 ⊆ boundaryPart 0` and
`boundaryPart 2 - 1 ⊆ boundaryPart 0`. We prove directly under standard Lean axioms that the
associated ternary digit-support union `A = ⋃ i, Nat.gadicSet 3 (boundaryPart i)` is an asymptotic
additive basis of order `3` whose `3`-fold sumset after removing `3 ∈ A` still satisfies
`3 • (A \ {3}) = Set.Ici 3`, so `A.essentialSumset 3 3 = ∅` and `A` is not minimal. Hence the
strict base inequality `h < g` cannot in general be relaxed to `h ≤ g`.

## Main declarations

- `Papers.arxiv_2610_23152.boundaryPart`, `Papers.arxiv_2610_23152.boundaryPart_def`,
  `Papers.arxiv_2610_23152.mem_boundaryPart_zero_iff`,
  `Papers.arxiv_2610_23152.mem_boundaryPart_one_iff`,
  `Papers.arxiv_2610_23152.mem_boundaryPart_two_iff`:
  explicit `3`-partition of `ℕ` at the boundary `g = h = 3` and its membership characterizations.
- `Papers.arxiv_2610_23152.pairwise_disjoint_boundaryPart`,
  `Papers.arxiv_2610_23152.iUnion_boundaryPart`,
  `Papers.arxiv_2610_23152.infinite_boundaryPart`:
  pairwise disjointness, exhaustiveness over `ℕ`, and infinitude of each part `boundaryPart i`.
- `Papers.arxiv_2610_23152.zero_mem_boundaryPart_zero`,
  `Papers.arxiv_2610_23152.one_mem_boundaryPart_zero`,
  `Papers.arxiv_2610_23152.pred_mem_boundaryPart_zero_of_mem_one`,
  `Papers.arxiv_2610_23152.pred_mem_boundaryPart_zero_of_mem_two`:
  containment `{0, 1} ⊆ boundaryPart 0` and predecessor shift inclusions from `boundaryPart 1` and
  `boundaryPart 2` into `boundaryPart 0`.
- `Papers.arxiv_2610_23152.isAsymptoticAddBasisOfOrder_boundaryPart`,
  `Papers.arxiv_2610_23152.three_mem_iUnion_gadicSet_boundaryPart`,
  `Papers.arxiv_2610_23152.nsmul_three_sdiff_three_boundaryPart`,
  `Papers.arxiv_2610_23152.essentialSumset_three_boundaryPart`,
  `Papers.arxiv_2610_23152.not_isMinimalAsymptoticAddBasisOfOrder_boundaryPart`,
  `Papers.arxiv_2610_23152.exists_partition_eq_base_not_isMinimalAsymptoticAddBasisOfOrder`:
  order-`3` basis completeness, exact `3`-fold sumset after deleting `3`, empty essential sumset at
  `3`, non-minimality of `⋃ i, Nat.gadicSet 3 (boundaryPart i)`, and existential boundary
  counterexample at `g = h = 3`.

## Source correspondence

- `Tang261016.tex` (`arXiv:2610.23152v1`):
  - Remark 1.2:
    `Papers.arxiv_2610_23152.boundaryPart`,
    `Papers.arxiv_2610_23152.pairwise_disjoint_boundaryPart`,
    `Papers.arxiv_2610_23152.iUnion_boundaryPart`,
    `Papers.arxiv_2610_23152.infinite_boundaryPart`,
    `Papers.arxiv_2610_23152.zero_mem_boundaryPart_zero`,
    `Papers.arxiv_2610_23152.one_mem_boundaryPart_zero`,
    `Papers.arxiv_2610_23152.pred_mem_boundaryPart_zero_of_mem_one`,
    `Papers.arxiv_2610_23152.pred_mem_boundaryPart_zero_of_mem_two`,
    `Papers.arxiv_2610_23152.isAsymptoticAddBasisOfOrder_boundaryPart`,
    `Papers.arxiv_2610_23152.three_mem_iUnion_gadicSet_boundaryPart`,
    `Papers.arxiv_2610_23152.nsmul_three_sdiff_three_boundaryPart`,
    `Papers.arxiv_2610_23152.essentialSumset_three_boundaryPart`,
    `Papers.arxiv_2610_23152.not_isMinimalAsymptoticAddBasisOfOrder_boundaryPart`,
    `Papers.arxiv_2610_23152.exists_partition_eq_base_not_isMinimalAsymptoticAddBasisOfOrder`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23152

open scoped Pointwise

/-! ### 1. Explicit Boundary Partition at `g = h = 3` and Shift Properties -/

/-- Explicit `3`-partition of `ℕ` into infinite sets at the boundary `g = h = 3`, with parts
`boundaryPart 0 = {2m : m ∈ ℕ} ∪ {1}`, `boundaryPart 1 = {4m + 1 : m ≥ 1}`, and
`boundaryPart 2 = {4m + 3 : m ∈ ℕ}`. -/
def boundaryPart : Fin 3 → Set ℕ
  | 0 => {n : ℕ | ∃ m, n = 2 * m} ∪ {1}
  | 1 => {n : ℕ | ∃ m ≥ 1, n = 4 * m + 1}
  | 2 => {n : ℕ | ∃ m, n = 4 * m + 3}

/-- Definitional case split for `Papers.arxiv_2610_23152.boundaryPart`. -/
theorem boundaryPart_def (i : Fin 3) :
    boundaryPart i =
      match i with
      | 0 => {n : ℕ | ∃ m, n = 2 * m} ∪ {1}
      | 1 => {n : ℕ | ∃ m ≥ 1, n = 4 * m + 1}
      | 2 => {n : ℕ | ∃ m, n = 4 * m + 3} := by
  fin_cases i <;> rfl

/-- Membership characterization for `boundaryPart 0`. -/
@[simp, grind =]
theorem mem_boundaryPart_zero_iff {n : ℕ} :
    n ∈ boundaryPart 0 ↔ (∃ m, n = 2 * m) ∨ n = 1 :=
  Iff.rfl

/-- Membership characterization for `boundaryPart 1`. -/
@[simp, grind =]
theorem mem_boundaryPart_one_iff {n : ℕ} :
    n ∈ boundaryPart 1 ↔ ∃ m ≥ 1, n = 4 * m + 1 :=
  Iff.rfl

/-- Membership characterization for `boundaryPart 2`. -/
@[simp, grind =]
theorem mem_boundaryPart_two_iff {n : ℕ} :
    n ∈ boundaryPart 2 ↔ ∃ m, n = 4 * m + 3 :=
  Iff.rfl

/-- The three parts of `boundaryPart` are pairwise disjoint. -/
theorem pairwise_disjoint_boundaryPart : Pairwise (Function.onFun Disjoint boundaryPart) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro n hni hnj
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_boundaryPart_zero_iff,
      mem_boundaryPart_one_iff, mem_boundaryPart_two_iff] at hij hni hnj
  · exact hij rfl
  · rcases hni with ⟨m, rfl⟩ | rfl <;> obtain ⟨k, hk, hnk⟩ := hnj <;> omega
  · rcases hni with ⟨m, rfl⟩ | rfl <;> obtain ⟨k, hnk⟩ := hnj <;> omega
  · obtain ⟨k, hk, rfl⟩ := hni
    rcases hnj with ⟨m, hm⟩ | hm <;> omega
  · exact hij rfl
  · obtain ⟨k₁, _, rfl⟩ := hni
    obtain ⟨k₂, hk₂⟩ := hnj
    omega
  · obtain ⟨k, rfl⟩ := hni
    rcases hnj with ⟨m, hm⟩ | hm <;> omega
  · obtain ⟨k₁, rfl⟩ := hni
    obtain ⟨k₂, _, hk₂⟩ := hnj
    omega
  · exact hij rfl

/-- The union of the three parts of `boundaryPart` covers all of `ℕ`. -/
theorem iUnion_boundaryPart : ⋃ i, boundaryPart i = Set.univ := by
  ext n
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases heven : n % 2 = 0
  · exact ⟨0, Or.inl ⟨n / 2, by omega⟩⟩
  · by_cases hn1 : n = 1
    · exact ⟨0, Or.inr hn1⟩
    · by_cases hmod4 : n % 4 = 1
      · exact ⟨1, n / 4, by omega, by omega⟩
      · exact ⟨2, n / 4, by omega⟩

/-- Every part `boundaryPart i` (`i : Fin 3`) is infinite. -/
theorem infinite_boundaryPart (i : Fin 3) : (boundaryPart i).Infinite := by
  fin_cases i
  · refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ 2 * m)
      fun a b h ↦ by dsimp at h; omega).mono ?_
    rintro _ ⟨m, rfl⟩
    exact Or.inl ⟨m, rfl⟩
  · refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ 4 * (m + 1) + 1)
      fun a b h ↦ by dsimp at h; omega).mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨m + 1, by omega, rfl⟩
  · refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ 4 * m + 3)
      fun a b h ↦ by dsimp at h; omega).mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨m, rfl⟩

/-- `0` belongs to `boundaryPart 0`. -/
theorem zero_mem_boundaryPart_zero : 0 ∈ boundaryPart 0 :=
  Or.inl ⟨0, rfl⟩

/-- `1` belongs to `boundaryPart 0`. -/
theorem one_mem_boundaryPart_zero : 1 ∈ boundaryPart 0 :=
  Or.inr rfl

/-- Every element `w ∈ boundaryPart 1` satisfies `1 ≤ w` and `w - 1 ∈ boundaryPart 0`. -/
theorem pred_mem_boundaryPart_zero_of_mem_one {w : ℕ} (hw : w ∈ boundaryPart 1) :
    1 ≤ w ∧ w - 1 ∈ boundaryPart 0 := by
  obtain ⟨m, _, rfl⟩ := hw
  exact ⟨by omega, Or.inl ⟨2 * m, by omega⟩⟩

/-- Every element `w ∈ boundaryPart 2` satisfies `1 ≤ w` and `w - 1 ∈ boundaryPart 0`. -/
theorem pred_mem_boundaryPart_zero_of_mem_two {w : ℕ} (hw : w ∈ boundaryPart 2) :
    1 ≤ w ∧ w - 1 ∈ boundaryPart 0 := by
  obtain ⟨m, rfl⟩ := hw
  exact ⟨by omega, Or.inl ⟨2 * m + 1, by omega⟩⟩

/-- The ternary digit-support union `⋃ i, Nat.gadicSet 3 (boundaryPart i)` is an asymptotic additive
basis of order `3`. -/
theorem isAsymptoticAddBasisOfOrder_boundaryPart :
    (⋃ i, Nat.gadicSet 3 (boundaryPart i)).IsAsymptoticAddBasisOfOrder 3 :=
  Nat.isAsymptoticAddBasisOfOrder_iUnion_gadicSet (by decide) (by decide) iUnion_boundaryPart

/-! ### 2. Splitting Helper Lemmas in `A \ {3}` -/

/-- `3 = 1 * 3 ^ 1` belongs to `⋃ i, Nat.gadicSet 3 (boundaryPart i)`. -/
theorem three_mem_iUnion_gadicSet_boundaryPart :
    3 ∈ ⋃ i, Nat.gadicSet 3 (boundaryPart i) := by
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  simpa using Nat.mul_pow_mem_gadicSet (g := 3) (c := 1) (r := 1) le_rfl (by decide)
    one_mem_boundaryPart_zero

private lemma three_mem_gadicSet_boundaryPart_zero :
    3 ∈ Nat.gadicSet 3 (boundaryPart 0) := by
  simpa using Nat.mul_pow_mem_gadicSet (g := 3) (c := 1) (r := 1) le_rfl (by decide)
    one_mem_boundaryPart_zero

private lemma add_mul_pow_mem_gadicSet_boundaryPart_zero {c₀ c₁ ℓ : ℕ} (hc₀1 : 1 ≤ c₀)
    (hc₀2 : c₀ ≤ 2) (hc₁1 : 1 ≤ c₁) (hc₁2 : c₁ ≤ 2) (hℓ1 : 1 ≤ ℓ) (hℓW : ℓ ∈ boundaryPart 0) :
    c₀ + c₁ * 3 ^ ℓ ∈ Nat.gadicSet 3 (boundaryPart 0) := by
  let F : Finset ℕ := {0, ℓ}
  let a : ℕ → ℕ := fun f ↦ if f = 0 then c₀ else c₁
  have h0ℓ : 0 ≠ ℓ := by omega
  have ha_lt : ∀ f ∈ F, a f < 3 := by
    intro f _
    dsimp [a]
    split_ifs <;> omega
  have hsum : ∑ f ∈ F, a f * 3 ^ f = c₀ + c₁ * 3 ^ ℓ := by
    rw [Finset.sum_pair h0ℓ]
    simp [a, h0ℓ.symm]
  rw [Nat.mem_gadicSet_iff (by decide : 2 ≤ 3)]
  refine ⟨by omega, fun r hr_ne ↦ ?_⟩
  rw [← hsum, Nat.radixDigit_sum_finset (by decide : 2 ≤ 3) F ha_lt r] at hr_ne
  by_cases hrF : r ∈ F
  · rcases Finset.mem_insert.mp hrF with rfl | hrℓ
    · exact zero_mem_boundaryPart_zero
    · rw [Finset.mem_singleton.mp hrℓ]
      exact hℓW
  · simp [hrF] at hr_ne

private lemma one_mem_sdiff_three_boundaryPart :
    1 ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3} := by
  refine ⟨Set.mem_iUnion.mpr ⟨0, ?_⟩, by simp⟩
  simpa using Nat.mul_pow_mem_gadicSet (g := 3) (c := 1) (r := 0) le_rfl (by decide)
    zero_mem_boundaryPart_zero

private lemma two_mem_sdiff_three_boundaryPart :
    2 ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3} := by
  refine ⟨Set.mem_iUnion.mpr ⟨0, ?_⟩, by simp⟩
  simpa using Nat.mul_pow_mem_gadicSet (g := 3) (c := 2) (r := 0) (by decide) le_rfl
    zero_mem_boundaryPart_zero

private lemma four_mem_sdiff_three_boundaryPart :
    4 ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3} := by
  refine ⟨Set.mem_iUnion.mpr ⟨0, ?_⟩, by simp⟩
  simpa using add_mul_pow_mem_gadicSet_boundaryPart_zero (c₀ := 1) (c₁ := 1) (ℓ := 1) le_rfl
    (by decide) le_rfl (by decide) le_rfl one_mem_boundaryPart_zero

private lemma five_mem_sdiff_three_boundaryPart :
    5 ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3} := by
  refine ⟨Set.mem_iUnion.mpr ⟨0, ?_⟩, by simp⟩
  simpa using add_mul_pow_mem_gadicSet_boundaryPart_zero (c₀ := 2) (c₁ := 1) (ℓ := 1) (by decide)
    le_rfl le_rfl (by decide) le_rfl one_mem_boundaryPart_zero

private lemma exists_add_mem_sdiff_three_of_two_le {y : ℕ}
    (hyA : y ∈ ⋃ i, Nat.gadicSet 3 (boundaryPart i)) (hy2 : 2 ≤ y) :
    ∃ y₁ ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3},
      ∃ y₂ ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3}, y = y₁ + y₂ := by
  have h1 := one_mem_sdiff_three_boundaryPart
  have h2 := two_mem_sdiff_three_boundaryPart
  have h4 := four_mem_sdiff_three_boundaryPart
  have h5 := five_mem_sdiff_three_boundaryPart
  by_cases hy8 : y ≤ 8
  · have hy_cases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
    rcases hy_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, h1, 1, h1, rfl⟩
    · exact ⟨1, h1, 2, h2, rfl⟩
    · exact ⟨2, h2, 2, h2, rfl⟩
    · exact ⟨1, h1, 4, h4, rfl⟩
    · exact ⟨2, h2, 4, h4, rfl⟩
    · exact ⟨2, h2, 5, h5, rfl⟩
    · exact ⟨4, h4, 4, h4, rfl⟩
  · have hy9 : 9 ≤ y := by omega
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hyA
    obtain ⟨_, hsupp⟩ := (Nat.mem_gadicSet_iff (by decide : 2 ≤ 3)).mp hyi
    obtain ⟨k, ℓ, _, _, hℓ_pos, _, hmax⟩ :=
      Nat.exists_min_max_radixDigit_pos (by decide : 2 ≤ 3) (by omega : 0 < y)
    let R : ℕ := max y (ℓ + 1)
    have hyR : y < 3 ^ R := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_pow_self (by decide))
    have hy_sum_succ : y = ∑ r ∈ Finset.range (ℓ + 1), Nat.radixDigit 3 r y * 3 ^ r := by
      conv_lhs => rw [Nat.eq_sum_radixDigit_of_lt_pow (by decide) hyR]
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun r _ hr_not ↦ ?_
      rw [hmax r (by rw [Finset.mem_range] at hr_not; omega), zero_mul]
    have hy_lt_succ : y < 3 ^ (ℓ + 1) := by
      rw [hy_sum_succ]
      exact Nat.sum_radixDigit_mul_pow_lt (by decide : 2 ≤ 3)
        fun r _ ↦ Nat.radixDigit_lt (by decide) r y
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt2
      have hpow_le : 3 ^ (ℓ + 1) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow9 : 9 ≤ 3 ^ ℓ := by
      calc
        9 = 3 ^ 2 := rfl
        _ ≤ 3 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ2
    let c : ℕ := Nat.radixDigit 3 ℓ y
    have hc1 : 1 ≤ c := hℓ_pos
    have hc2 : c ≤ 2 := Nat.radixDigit_le_pred (by decide) ℓ y
    have hℓi : ℓ ∈ boundaryPart i := hsupp ℓ (by omega)
    let yLow : ℕ := ∑ r ∈ Finset.range ℓ, Nat.radixDigit 3 r y * 3 ^ r
    let yTop : ℕ := c * 3 ^ ℓ
    have hy_decomp : y = yLow + yTop := by
      rw [hy_sum_succ, Finset.sum_range_succ]
    have hyTop_B : yTop ∈ (⋃ j, Nat.gadicSet 3 (boundaryPart j)) \ {3} := by
      refine ⟨Set.mem_iUnion.mpr ⟨i, Nat.mul_pow_mem_gadicSet hc1 hc2 hℓi⟩, ?_⟩
      rw [Set.mem_singleton_iff]
      dsimp [yTop]
      nlinarith
    rcases eq_or_lt_of_le (Nat.zero_le yLow) with hyLow0 | hyLow_pos
    · have hy_mono : y = c * 3 ^ ℓ := by
        rw [hy_decomp, ← hyLow0, zero_add]
      by_cases hc_eq2 : c = 2
      · have hmon_B : 1 * 3 ^ ℓ ∈ (⋃ j, Nat.gadicSet 3 (boundaryPart j)) \ {3} := by
          refine ⟨Set.mem_iUnion.mpr ⟨i, Nat.mul_pow_mem_gadicSet le_rfl (by decide) hℓi⟩, ?_⟩
          rw [Set.mem_singleton_iff]
          omega
        exact ⟨1 * 3 ^ ℓ, hmon_B, 1 * 3 ^ ℓ, hmon_B, by rw [hy_mono, hc_eq2]; ring⟩
      · have hc_eq1 : c = 1 := by omega
        by_cases hℓ_eq2 : ℓ = 2
        · refine ⟨4, h4, 5, h5, ?_⟩
          rw [hy_mono, hc_eq1, hℓ_eq2]
          decide
        · have hℓ3 : 3 ≤ ℓ := by omega
          have hpow_pred9 : 9 ≤ 3 ^ (ℓ - 1) := by
            calc
              9 = 3 ^ 2 := rfl
              _ ≤ 3 ^ (ℓ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_boundaryPart.symm ▸ Set.mem_univ (ℓ - 1))
          have hmon1_B : 1 * 3 ^ (ℓ - 1) ∈ (⋃ q, Nat.gadicSet 3 (boundaryPart q)) \ {3} := by
            refine ⟨Set.mem_iUnion.mpr ⟨j, Nat.mul_pow_mem_gadicSet le_rfl (by decide) hj⟩, ?_⟩
            rw [Set.mem_singleton_iff]
            omega
          have hmon2_B : 2 * 3 ^ (ℓ - 1) ∈ (⋃ q, Nat.gadicSet 3 (boundaryPart q)) \ {3} := by
            refine ⟨Set.mem_iUnion.mpr ⟨j, Nat.mul_pow_mem_gadicSet (by decide) le_rfl hj⟩, ?_⟩
            rw [Set.mem_singleton_iff]
            omega
          refine ⟨1 * 3 ^ (ℓ - 1), hmon1_B, 2 * 3 ^ (ℓ - 1), hmon2_B, ?_⟩
          calc
            y = 1 * 3 ^ ℓ := by rw [hy_mono, hc_eq1]
            _ = 3 ^ ((ℓ - 1) + 1) := by rw [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
            _ = 3 ^ (ℓ - 1) * 3 := Nat.pow_succ 3 (ℓ - 1)
            _ = 1 * 3 ^ (ℓ - 1) + 2 * 3 ^ (ℓ - 1) := by ring
    · have hyLow_i : yLow ∈ Nat.gadicSet 3 (boundaryPart i) := by
        rw [Nat.mem_gadicSet_iff (by decide : 2 ≤ 3)]
        refine ⟨hyLow_pos, fun r hr_ne ↦ ?_⟩
        rw [Nat.radixDigit_sum_range (by decide : 2 ≤ 3)
          (fun s _ ↦ Nat.radixDigit_lt (by decide) s y) r] at hr_ne
        by_cases hrℓ : r < ℓ
        · rw [ite_eq_left hrℓ] at hr_ne
          exact hsupp r hr_ne
        · rw [ite_eq_right hrℓ] at hr_ne
          exact absurd rfl hr_ne
      by_cases hyLow3 : yLow = 3
      · have hi0 : i = 0 := by
          by_contra hi_ne
          have hdisj := Nat.disjoint_gadicSet_of_disjoint (by decide : 2 ≤ 3)
            (pairwise_disjoint_boundaryPart hi_ne)
          exact Set.disjoint_left.mp hdisj (hyLow3 ▸ hyLow_i) three_mem_gadicSet_boundaryPart_zero
        have hℓ0 : ℓ ∈ boundaryPart 0 := hi0 ▸ hℓi
        have h2top_B : 2 + c * 3 ^ ℓ ∈ (⋃ j, Nat.gadicSet 3 (boundaryPart j)) \ {3} := by
          refine ⟨Set.mem_iUnion.mpr ⟨0,
            add_mul_pow_mem_gadicSet_boundaryPart_zero (by decide) le_rfl hc1 hc2 (by omega) hℓ0⟩,
            ?_⟩
          rw [Set.mem_singleton_iff]
          nlinarith
        exact ⟨1, h1, 2 + c * 3 ^ ℓ, h2top_B, by dsimp [yTop] at hy_decomp; omega⟩
      · have hyLow_B : yLow ∈ (⋃ j, Nat.gadicSet 3 (boundaryPart j)) \ {3} :=
          ⟨Set.mem_iUnion.mpr ⟨i, hyLow_i⟩, hyLow3⟩
        exact ⟨yLow, hyLow_B, yTop, hyTop_B, hy_decomp⟩

/-! ### 3. Exact `3`-Fold Sumset of `A \ {3}` and Non-Minimality -/

private lemma mem_three_nsmul_of_add {S : Set ℕ} {n x₀ x₁ x₂ : ℕ} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S)
    (hx₂ : x₂ ∈ S) (hsum : n = x₀ + x₁ + x₂) :
    n ∈ 3 • S := by
  rw [Set.mem_nsmul_iff_exists_fin_sum]
  refine ⟨![x₀, x₁, x₂], ?_, ?_⟩
  · intro p
    fin_cases p <;> assumption
  · simp [Fin.sum_univ_three, hsum, add_assoc]

private lemma mem_three_nsmul_sdiff_three_of_mem_iUnion {n : ℕ}
    (hnA : n ∈ ⋃ i, Nat.gadicSet 3 (boundaryPart i)) (hn3 : 3 ≤ n) :
    n ∈ 3 • ((⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3}) := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := exists_add_mem_sdiff_three_of_two_le hnA (by omega)
  by_cases hw₁2 : 2 ≤ w₁
  · obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := exists_add_mem_sdiff_three_of_two_le hw₁.1 hw₁2
    exact mem_three_nsmul_of_add hx₁ hx₂ hw₂ (by omega)
  · obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := exists_add_mem_sdiff_three_of_two_le hw₂.1 (by omega)
    exact mem_three_nsmul_of_add hw₁ hx₁ hx₂ (by omega)

private lemma mem_three_nsmul_sdiff_three_of_add_two {n v₁ v₂ : ℕ}
    (hv₁ : v₁ ∈ ⋃ i, Nat.gadicSet 3 (boundaryPart i))
    (hv₂ : v₂ ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3}) (hn3 : 3 ≤ n)
    (hsum : n = v₁ + v₂) :
    n ∈ 3 • ((⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3}) := by
  by_cases hv₁3 : v₁ = 3
  · exact mem_three_nsmul_of_add one_mem_sdiff_three_boundaryPart two_mem_sdiff_three_boundaryPart
      hv₂ (by omega)
  · have hv₁B : v₁ ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3} := ⟨hv₁, hv₁3⟩
    by_cases hv₁2 : 2 ≤ v₁
    · obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := exists_add_mem_sdiff_three_of_two_le hv₁ hv₁2
      exact mem_three_nsmul_of_add hx₁ hx₂ hv₂ (by omega)
    · obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := exists_add_mem_sdiff_three_of_two_le hv₂.1 (by omega)
      exact mem_three_nsmul_of_add hv₁B hx₁ hx₂ (by omega)

private lemma three_le_and_pred_mem_of_mem_one_or_two {r : ℕ}
    (hr : r ∈ boundaryPart 1 ∨ r ∈ boundaryPart 2) :
    3 ≤ r ∧ r - 1 ∈ boundaryPart 0 := by
  rcases hr with hr1 | hr2
  · obtain ⟨m, hm, rfl⟩ := hr1
    exact ⟨by omega, (pred_mem_boundaryPart_zero_of_mem_one ⟨m, hm, rfl⟩).2⟩
  · obtain ⟨m, rfl⟩ := hr2
    exact ⟨by omega, (pred_mem_boundaryPart_zero_of_mem_two ⟨m, rfl⟩).2⟩

private lemma mem_three_nsmul_sdiff_three_of_three_add_sum {n : ℕ} {S : Finset ℕ}
    (hS : ∀ r ∈ S, r ∈ boundaryPart 1 ∨ r ∈ boundaryPart 2)
    (hn : n = 3 + ∑ r ∈ S, Nat.radixDigit 3 r n * 3 ^ r) :
    n ∈ 3 • ((⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3}) := by
  classical
  let T : Finset ℕ := S.image (· - 1)
  have hInj : Set.InjOn (· - 1) (↑S : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp at heq
    have h1 := (three_le_and_pred_mem_of_mem_one_or_two (hS r₁ hr₁)).1
    have h2 := (three_le_and_pred_mem_of_mem_one_or_two (hS r₂ hr₂)).1
    omega
  have hT_ge2 : ∀ q ∈ T, 2 ≤ q ∧ q ∈ boundaryPart 0 := by
    intro q hq
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hr3, hr0⟩ := three_le_and_pred_mem_of_mem_one_or_two (hS r hrS)
    exact ⟨by omega, hr0⟩
  have h0notT : 0 ∉ T := fun h0 ↦ by have := (hT_ge2 0 h0).1; omega
  have h1notT : 1 ∉ T := fun h1 ↦ by have := (hT_ge2 1 h1).1; omega
  let a : ℕ → ℕ := fun q ↦ if q = 0 then 1 else Nat.radixDigit 3 (q + 1) n
  let u : ℕ := ∑ q ∈ insert 0 T, a q * 3 ^ q
  have ha_lt : ∀ q ∈ insert 0 T, a q < 3 := by
    intro q _
    dsimp [a]
    split_ifs
    · decide
    · exact Nat.radixDigit_lt (by decide) (q + 1) n
  have hu_split : u = 1 + ∑ q ∈ T, Nat.radixDigit 3 (q + 1) n * 3 ^ q := by
    dsimp [u]
    rw [Finset.sum_insert h0notT]
    have h0 : a 0 * 3 ^ 0 = 1 := by simp [a]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq0 : q ≠ 0 := by have := (hT_ge2 q hq).1; omega
    simp [a, hq0]
  have h3u : 3 * u = n := by
    have hshift :
        3 * ∑ q ∈ T, Nat.radixDigit 3 (q + 1) n * 3 ^ q =
          ∑ r ∈ S, Nat.radixDigit 3 r n * 3 ^ r := by
      dsimp [T]
      rw [Finset.sum_image hInj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hrS ↦ ?_
      have hr3 : 3 ≤ r := (three_le_and_pred_mem_of_mem_one_or_two (hS r hrS)).1
      have hr_sub : r - 1 + 1 = r := by omega
      calc
        3 * (Nat.radixDigit 3 (r - 1 + 1) n * 3 ^ (r - 1))
            = Nat.radixDigit 3 r n * (3 ^ (r - 1) * 3) := by rw [hr_sub]; ring
        _ = Nat.radixDigit 3 r n * 3 ^ r := by
              rw [← pow_succ, hr_sub]
    rw [hu_split, mul_add, mul_one, hshift, ← hn]
  have hu0 : u ∈ Nat.gadicSet 3 (boundaryPart 0) := by
    rw [Nat.mem_gadicSet_iff (by decide : 2 ≤ 3)]
    refine ⟨by omega, fun s hs_ne ↦ ?_⟩
    dsimp [u] at hs_ne
    rw [Nat.radixDigit_sum_finset (by decide : 2 ≤ 3) (insert 0 T) ha_lt s] at hs_ne
    by_cases hs : s ∈ insert 0 T
    · rcases Finset.mem_insert.mp hs with rfl | hsT
      · exact zero_mem_boundaryPart_zero
      · exact (hT_ge2 s hsT).2
    · simp [hs] at hs_ne
  have hu_ne3 : u ≠ 3 := by
    intro hu3
    have hd1 : Nat.radixDigit 3 1 u = 0 := by
      dsimp [u]
      rw [Nat.radixDigit_sum_finset (by decide : 2 ≤ 3) (insert 0 T) ha_lt 1]
      have h1not : 1 ∉ insert 0 T := by simp [h1notT]
      rw [ite_eq_right h1not]
    rw [hu3] at hd1
    exact absurd hd1 (by decide)
  have huB : u ∈ (⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3} :=
    ⟨Set.mem_iUnion.mpr ⟨0, hu0⟩, hu_ne3⟩
  exact mem_three_nsmul_of_add huB huB huB (by omega)

/-- After removing `3`, the `3`-fold sumset of `⋃ i, Nat.gadicSet 3 (boundaryPart i)` still equals
`Set.Ici 3 = {n : ℕ | 3 ≤ n}`. -/
theorem nsmul_three_sdiff_three_boundaryPart :
    3 • ((⋃ i, Nat.gadicSet 3 (boundaryPart i)) \ {3}) = Set.Ici 3 := by
  classical
  let A : Set ℕ := ⋃ i, Nat.gadicSet 3 (boundaryPart i)
  let B : Set ℕ := A \ {3}
  apply Set.Subset.antisymm
  · calc
      3 • B ⊆ 3 • A := Set.nsmul_subset_nsmul_left Set.sdiff_subset
      _ = Set.Ici 3 :=
        Nat.nsmul_iUnion_gadicSet_eq_Ici (by decide) (by decide) iUnion_boundaryPart
  · intro n hn
    rw [Set.mem_Ici] at hn
    let F : Fin 3 → Finset ℕ := fun i ↦ (Finset.range n).filter (· ∈ boundaryPart i)
    let z : Fin 3 → ℕ := fun i ↦ ∑ r ∈ F i, Nat.radixDigit 3 r n * 3 ^ r
    have hz_digit : ∀ (i : Fin 3) (r : ℕ),
        Nat.radixDigit 3 r (z i) = if r ∈ boundaryPart i then Nat.radixDigit 3 r n else 0 := by
      intro i r
      have hd_lt : ∀ f ∈ F i, Nat.radixDigit 3 f n < 3 :=
        fun f _ ↦ Nat.radixDigit_lt (by decide) f n
      rw [Nat.radixDigit_sum_finset (by decide : 2 ≤ 3) (F i) hd_lt r]
      by_cases hrW : r ∈ boundaryPart i
      · rw [ite_eq_left hrW]
        by_cases hrn : r < n
        · have hrF : r ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrn, hrW⟩
          rw [ite_eq_left hrF]
        · have hrF : r ∉ F i :=
            fun hmem ↦ hrn (Finset.mem_range.mp (Finset.mem_of_mem_filter r hmem))
          rw [ite_eq_right hrF]
          have hn_lt : n < 3 ^ r :=
            lt_of_lt_of_le (Nat.lt_pow_self (by decide))
              (Nat.pow_le_pow_right (by decide) (by omega))
          exact (Nat.radixDigit_of_lt_pow hn_lt).symm
      · have hrF : r ∉ F i := fun hmem ↦ hrW (Finset.mem_filter.mp hmem).2
        rw [ite_eq_right hrF, ite_eq_right hrW]
    have hz_col : ∀ s : ℕ, ∑ i : Fin 3, Nat.radixDigit 3 s (z i) = Nat.radixDigit 3 s n := by
      intro s
      obtain ⟨i₀, hsW⟩ := Set.mem_iUnion.mp (iUnion_boundaryPart.symm ▸ Set.mem_univ s)
      rw [Finset.sum_eq_single i₀]
      · rw [hz_digit i₀ s, ite_eq_left hsW]
      · intro i _ hne
        have hsnot : s ∉ boundaryPart i :=
          Set.disjoint_left.mp (pairwise_disjoint_boundaryPart hne.symm) hsW
        rw [hz_digit i s, ite_eq_right hsnot]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    have hz_sum : z 0 + z 1 + z 2 = n := by
      rw [← Fin.sum_univ_three]
      refine Nat.eq_of_forall_radixDigit_eq (by decide : 2 ≤ 3) fun r ↦ ?_
      rw [Nat.radixDigit_fin_sum_of_sum_lt (by decide : 2 ≤ 3)
        (fun s ↦ (hz_col s).trans_lt (Nat.radixDigit_lt (by decide) s n)) r, hz_col r]
    have hz_mem : ∀ i, 0 < z i → z i ∈ Nat.gadicSet 3 (boundaryPart i) := by
      intro i hzi
      rw [Nat.mem_gadicSet_iff (by decide : 2 ≤ 3)]
      refine ⟨hzi, fun r hr_ne ↦ ?_⟩
      by_contra hrW
      rw [hz_digit i r, ite_eq_right hrW] at hr_ne
      exact hr_ne rfl
    have hz_B_of_ne_zero : ∀ {i : Fin 3}, i ≠ 0 → 0 < z i → z i ∈ B := by
      intro i hi0 hzi
      have hmem_i := hz_mem i hzi
      refine ⟨Set.mem_iUnion.mpr ⟨i, hmem_i⟩, fun hz3 ↦ ?_⟩
      have hdisj := Nat.disjoint_gadicSet_of_disjoint (by decide : 2 ≤ 3)
        (pairwise_disjoint_boundaryPart hi0)
      rw [hz3] at hmem_i
      exact Set.disjoint_left.mp hdisj hmem_i three_mem_gadicSet_boundaryPart_zero
    rcases eq_or_lt_of_le (Nat.zero_le (z 0)) with hz0 | hz0_pos <;>
      rcases eq_or_lt_of_le (Nat.zero_le (z 1)) with hz1 | hz1_pos <;>
      rcases eq_or_lt_of_le (Nat.zero_le (z 2)) with hz2 | hz2_pos
    · omega
    · have hn_eq : n = z 2 := by omega
      exact hn_eq ▸ mem_three_nsmul_sdiff_three_of_mem_iUnion
        (Set.mem_iUnion.mpr ⟨2, hz_mem 2 hz2_pos⟩) (hn_eq ▸ hn)
    · have hn_eq : n = z 1 := by omega
      exact hn_eq ▸ mem_three_nsmul_sdiff_three_of_mem_iUnion
        (Set.mem_iUnion.mpr ⟨1, hz_mem 1 hz1_pos⟩) (hn_eq ▸ hn)
    · exact mem_three_nsmul_sdiff_three_of_add_two (Set.mem_iUnion.mpr ⟨1, hz_mem 1 hz1_pos⟩)
        (hz_B_of_ne_zero (by decide) hz2_pos) hn (by omega)
    · have hn_eq : n = z 0 := by omega
      exact hn_eq ▸ mem_three_nsmul_sdiff_three_of_mem_iUnion
        (Set.mem_iUnion.mpr ⟨0, hz_mem 0 hz0_pos⟩) (hn_eq ▸ hn)
    · exact mem_three_nsmul_sdiff_three_of_add_two (Set.mem_iUnion.mpr ⟨0, hz_mem 0 hz0_pos⟩)
        (hz_B_of_ne_zero (by decide) hz2_pos) hn (by omega)
    · exact mem_three_nsmul_sdiff_three_of_add_two (Set.mem_iUnion.mpr ⟨0, hz_mem 0 hz0_pos⟩)
        (hz_B_of_ne_zero (by decide) hz1_pos) hn (by omega)
    · by_cases hz0_eq3 : z 0 = 3
      · have hF12_disj : Disjoint (F 1) (F 2) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          exact Set.disjoint_left.mp (pairwise_disjoint_boundaryPart (by decide : (1 : Fin 3) ≠ 2))
            (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr2).2
        have hF12_mem : ∀ r ∈ F 1 ∪ F 2, r ∈ boundaryPart 1 ∨ r ∈ boundaryPart 2 := by
          intro r hr
          rcases Finset.mem_union.mp hr with hr1 | hr2
          · exact Or.inl (Finset.mem_filter.mp hr1).2
          · exact Or.inr (Finset.mem_filter.mp hr2).2
        have hn_union : n = 3 + ∑ r ∈ F 1 ∪ F 2, Nat.radixDigit 3 r n * 3 ^ r := by
          rw [Finset.sum_union hF12_disj]
          change n = 3 + (z 1 + z 2)
          omega
        exact mem_three_nsmul_sdiff_three_of_three_add_sum hF12_mem hn_union
      · exact mem_three_nsmul_of_add ⟨Set.mem_iUnion.mpr ⟨0, hz_mem 0 hz0_pos⟩, hz0_eq3⟩
          (hz_B_of_ne_zero (by decide) hz1_pos) (hz_B_of_ne_zero (by decide) hz2_pos)
          (by omega)

/-- The essential sumset of `3` in the `3`-fold sumset of
`⋃ i, Nat.gadicSet 3 (boundaryPart i)` is empty. -/
theorem essentialSumset_three_boundaryPart :
    (⋃ i, Nat.gadicSet 3 (boundaryPart i)).essentialSumset 3 3 = ∅ := by
  rw [Set.essentialSumset_def,
    Nat.nsmul_iUnion_gadicSet_eq_Ici (by decide) (by decide) iUnion_boundaryPart,
    nsmul_three_sdiff_three_boundaryPart, Set.sdiff_self]

/-- The ternary digit-support union `⋃ i, Nat.gadicSet 3 (boundaryPart i)` is not a minimal
asymptotic additive basis of order `3`. -/
theorem not_isMinimalAsymptoticAddBasisOfOrder_boundaryPart :
    ¬ (⋃ i, Nat.gadicSet 3 (boundaryPart i)).IsMinimalAsymptoticAddBasisOfOrder 3 := by
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset]
  rintro ⟨_, hinf⟩
  have hess := hinf 3 three_mem_iUnion_gadicSet_boundaryPart
  rw [essentialSumset_three_boundaryPart] at hess
  exact hess Set.finite_empty

/-- At `g = h = 3`, there exists a partition of `ℕ` into `3` infinite pairwise disjoint sets whose
ternary digit-support union is an asymptotic additive basis of order `3` that fails to be
minimal. -/
theorem exists_partition_eq_base_not_isMinimalAsymptoticAddBasisOfOrder :
    ∃ W : Fin 3 → Set ℕ,
      Pairwise (Function.onFun Disjoint W) ∧
        (⋃ i, W i = Set.univ) ∧
        (∀ i, (W i).Infinite) ∧
        (⋃ i, Nat.gadicSet 3 (W i)).IsAsymptoticAddBasisOfOrder 3 ∧
        ¬ (⋃ i, Nat.gadicSet 3 (W i)).IsMinimalAsymptoticAddBasisOfOrder 3 :=
  ⟨boundaryPart, pairwise_disjoint_boundaryPart, iUnion_boundaryPart, infinite_boundaryPart,
    isAsymptoticAddBasisOfOrder_boundaryPart, not_isMinimalAsymptoticAddBasisOfOrder_boundaryPart⟩

end Papers.arxiv_2610_23152

end
