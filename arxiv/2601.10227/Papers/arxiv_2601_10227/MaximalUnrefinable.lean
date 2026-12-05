module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.MaximalWeightBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Maximal Unrefinable Partition Classification and Counterexamples

This module proves the reverse inclusion `\widetilde{U} \ \bar{U} ⊆ \widehat{U}_{rep}`, the
exact equality `\widetilde{U} \ \bar{U} = \widehat{U}_{rep}`, and explicit counterexamples to
the unamended inclusion `(\widetilde{U} \ \widehat{U}) ⊆ \bar{U}` from Proposition 4 of
Lorenzo Campioni, *Unrefinable Partitions into Distinct Parts and Numerical Semigroups*
(`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.diff_subset_repairedWidehatUSet`,
  `Papers.arxiv_2601_10227.maximalUnrefinableSet_diff_maxMissingUnrefinableSet_eq`,
  `Papers.arxiv_2601_10227.maximalUnrefinableSet_diff_repairedWidehatUSet_subset`: exact
  characterization `\widetilde{U} \ \bar{U} = \widehat{U}_{rep}` and repaired inclusion.
- `Papers.arxiv_2601_10227.doubleTailPartition_even_counterexample`,
  `Papers.arxiv_2601_10227.doubleTailPartition_three_counterexample`,
  `Papers.arxiv_2601_10227.not_maximalUnrefinableSet_diff_widehatUSet_subset`,
  `Papers.arxiv_2601_10227.completePartition_counterexample`,
  `Papers.arxiv_2601_10227.oddTailPartition_three_counterexample`: counterexamples to the
  unamended exceptional set `\widehat{U}`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:757-776` (Proposition 4): `diff_subset_repairedWidehatUSet`,
  `maximalUnrefinableSet_diff_maxMissingUnrefinableSet_eq`,
  `maximalUnrefinableSet_diff_repairedWidehatUSet_subset`,
  `doubleTailPartition_even_counterexample`, `doubleTailPartition_three_counterexample`,
  `not_maximalUnrefinableSet_diff_widehatUSet_subset`, `completePartition_counterexample`,
  `oddTailPartition_three_counterexample`.

## Formalization Notes

In `main.tex:757-769` (Proposition 4 of `arXiv:2601.10227v1`), the displayed exceptional set
`\widehat{U}` omits the even-parameter family `(1, ..., 2k - 2, 4k - 4)` of weight `T_{2k, 3}`
(`k ≥ 2`, including `(1, 2, 4)` at `N = 7`) from the second part of `[ACC, Proposition 2.9]`, as
well as the small-weight maximal unrefinable partitions `π_n` (`2 ≤ n ≤ 5`), `(1, 2, 3, 6)` at
`N = 12`, and `(1, 2, 3, 4, 7)` at `N = 17`.
-/

public section

namespace Papers.arxiv_2601_10227

section ClassificationAndCounterexamples

private lemma sigma_mk_distinct_eq_iff {N₁ N₂ : ℕ} {p₁ : N₁.Partition} {p₂ : N₂.Partition}
    (hp₁ : p₁ ∈ Nat.Partition.distincts N₁) (hp₂ : p₂ ∈ Nat.Partition.distincts N₂) :
    (⟨N₁, p₁⟩ : Σ N : ℕ, N.Partition) = ⟨N₂, p₂⟩ ↔ p₁.parts.toFinset = p₂.parts.toFinset := by
  constructor
  · exact congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.parts.toFinset)
  · intro h
    have hp₁' : p₁.parts.Nodup := by
      simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₁
    have hp₂' : p₂.parts.Nodup := by
      simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₂
    have hparts : p₁.parts = p₂.parts := by
      have hval := congrArg Finset.val h
      rwa [Multiset.toFinset_val, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hp₁', Multiset.dedup_eq_self.mpr hp₂'] at hval
    have hN : N₁ = N₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
    subst hN
    congr 1
    exact Nat.Partition.ext hparts

private lemma exists_unrefinable_with_largestPart {N B : ℕ} (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hsum : ∑ x ∈ S, x = N)
    (hB_mem : B ∈ S) (hB_max : ∀ x ∈ S, x ≤ B)
    (hunref : ∀ u v : ℕ, 1 ≤ u → u < v → v < B → u ∉ S → v ∉ S → u + v ∉ S) :
    ∃ ν : N.Partition, IsUnrefinable ν ∧ ν.largestPart = B := by
  let ν := distinctPartitionOfFinsetWithSum S hpos hsum
  have hBpos : 0 < B := hpos B hB_mem
  have hlp : ν.largestPart = B := by
    rw [Nat.Partition.largestPart_eq_iff hBpos]
    exact ⟨mem_parts_distinctPartitionOfFinsetWithSum.mpr hB_mem,
      fun x hx ↦ hB_max x (mem_parts_distinctPartitionOfFinsetWithSum.mp hx)⟩
  refine ⟨ν, isUnrefinable_iff_forall_pair_missingParts.mpr
    ⟨distinctPartitionOfFinsetWithSum_mem_distincts S hpos hsum, ?_⟩, hlp⟩
  intro u hu v hv huv
  rw [mem_missingParts_iff, hlp, mem_parts_distinctPartitionOfFinsetWithSum] at hu hv
  rw [mem_parts_distinctPartitionOfFinsetWithSum]
  have huB : u < B := lt_of_le_of_ne hu.1.2 (fun heq ↦ hu.2 (heq ▸ hB_mem))
  have hvB : v < B := lt_of_le_of_ne hv.1.2 (fun heq ↦ hv.2 (heq ▸ hB_mem))
  exact hunref u v hu.1.1 huv hvB hu.2 hv.2

private lemma exists_unrefinable_sdiff_one {N m d x B : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ m)
    (hmx : m < x) (hxB : x < B) (hN : N + d = triangularNumber m + x + B)
    (hb2 : B < 2 * m + 3) (hdx : x < d + m + 1) (hdB : d + x = B) :
    ∃ ν : N.Partition, IsUnrefinable ν ∧ ν.largestPart = B := by
  let S : Finset ℕ := (Finset.Icc 1 m \ {d}) ∪ {x, B}
  have hd_mem : d ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hd1, hd2⟩
  have hdisj : Disjoint (Finset.Icc 1 m \ {d}) ({x, B} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hz1).1).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2; omega
  have hs := Finset.sum_sdiff (s₁ := {d}) (s₂ := Finset.Icc 1 m) (f := fun i ↦ i)
    (Finset.singleton_subset_iff.mpr hd_mem)
  rw [Finset.sum_singleton, ← triangularNumber_def] at hs
  refine exists_unrefinable_with_largestPart S
    (fun z hz ↦ by
      simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hz; omega)
    (by dsimp [S]; rw [Finset.sum_union hdisj, Finset.sum_pair hxB.ne]; omega)
    (by simp [S])
    (fun z hz ↦ by
      simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hz; omega)
    (fun u v hu huv hvB huS hvS ↦ by
      simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at huS hvS ⊢; omega)

private lemma exists_unrefinable_sdiff_two {N m d₁ d₂ x B : ℕ} (hd₁ : 1 ≤ d₁)
    (hd₁₂ : d₁ < d₂) (hd₂ : d₂ ≤ m) (hmx : m < x) (hxB : x < B)
    (hN : N + d₁ + d₂ = triangularNumber m + x + B)
    (h12m : m < d₁ + d₂) (h12x : d₁ + d₂ ≠ x) (h12B : d₁ + d₂ < B)
    (hdx : x < d₁ + m + 1) (hdB : d₁ + x = B) (hd2B : B < d₂ + m + 1) :
    ∃ ν : N.Partition, IsUnrefinable ν ∧ ν.largestPart = B := by
  let S : Finset ℕ := (Finset.Icc 1 m \ {d₁, d₂}) ∪ {x, B}
  have hsub : ({d₁, d₂} : Finset ℕ) ⊆ Finset.Icc 1 m := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨hd₁, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, hd₂⟩
  have hdisj : Disjoint (Finset.Icc 1 m \ {d₁, d₂}) ({x, B} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hz1).1).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2; omega
  have hs := Finset.sum_sdiff (s₁ := {d₁, d₂}) (s₂ := Finset.Icc 1 m) (f := fun i ↦ i) hsub
  rw [Finset.sum_pair hd₁₂.ne, ← triangularNumber_def] at hs
  refine exists_unrefinable_with_largestPart S
    (fun z hz ↦ by
      simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hz; omega)
    (by dsimp [S]; rw [Finset.sum_union hdisj, Finset.sum_pair hxB.ne]; omega)
    (by simp [S])
    (fun z hz ↦ by
      simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hz; omega)
    (fun u v hu huv hvB huS hvS ↦ by
      simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at huS hvS ⊢; omega)

private lemma exists_unrefinable_inter_triangular {n r N : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r)
    (hrn : r ≤ n) (hN : N = triangularNumber n + r) :
    ∃ ν : N.Partition, IsUnrefinable ν ∧ 2 * n - 3 ≤ ν.largestPart := by
  have hTn1 : triangularNumber n = triangularNumber (n - 1) + n := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, triangularNumber_succ]
    omega
  by_cases hhigh : n - 3 ≤ r
  · have hex : ∃ ν : (triangularNumber (n - 1) + (n + r)).Partition,
        IsUnrefinable ν ∧ ν.largestPart = n + r :=
      ⟨prefixPlusOne (n - 1) (n + r) (by omega),
        prefixPlusOne_isUnrefinable (by omega) (by omega),
        largestPart_prefixPlusOne (by omega)⟩
    have hEq : triangularNumber (n - 1) + (n + r) = N := by omega
    obtain ⟨ν, hν, hlp⟩ := hEq ▸ hex
    exact ⟨ν, hν, by omega⟩
  · have hTn2 : triangularNumber (n - 1) = triangularNumber (n - 2) + (n - 1) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, triangularNumber_succ]
      omega
    rcases Nat.mod_two_eq_zero_or_one r with hre | hro
    · obtain ⟨d, hd⟩ : ∃ d, d = (2 * n - 4 - r) / 2 := ⟨_, rfl⟩
      obtain ⟨ν, hν, hlp⟩ := exists_unrefinable_sdiff_two (N := N) (m := n - 1)
        (d₁ := d) (d₂ := n - 2) (x := 2 * n - 3 - d) (B := 2 * n - 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨ν, hν, by omega⟩
    · obtain ⟨d, hd⟩ : ∃ d, d = (2 * n - 5 - r) / 2 := ⟨_, rfl⟩
      obtain ⟨ν, hν, hlp⟩ := exists_unrefinable_sdiff_one (N := N) (m := n - 2)
        (d := d) (x := 2 * n - 3 - d) (B := 2 * n - 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨ν, hν, by omega⟩

private lemma exists_unrefinable_beating_odd_minus_one {k N : ℕ} (hk : 2 ≤ k)
    (hN : N = triangularNumber (2 * k - 1) + (4 * k - 3)) :
    ∃ ν : N.Partition, IsUnrefinable ν ∧ 4 * k - 3 < ν.largestPart := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hN11 : N = 11 := by simp [triangularNumber_succ] at hN; omega
    obtain ⟨ν, hν, hlp⟩ := exists_unrefinable_with_largestPart (N := N) (B := 6) {1, 4, 6}
      (by decide) (by rw [hN11]; decide) (by decide) (by decide)
      (fun u v hu huv hvB huS hvS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huS hvS ⊢; omega)
    exact ⟨ν, hν, by omega⟩
  · have hTstep : triangularNumber (2 * k - 1) = triangularNumber (2 * k - 2) + (2 * k - 1) := by
      conv_lhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, triangularNumber_succ]
      omega
    obtain ⟨ν, hν, hlp⟩ := exists_unrefinable_sdiff_one (N := N) (m := 2 * k - 2)
      (d := k) (x := 3 * k - 2) (B := 4 * k - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨ν, hν, by omega⟩

private lemma exists_unrefinable_beating_even_minus_two {k N : ℕ} (hk : 2 ≤ k)
    (hN : N = triangularNumber (2 * k) + (4 * k - 2)) :
    ∃ ν : N.Partition, IsUnrefinable ν ∧ 4 * k - 2 < ν.largestPart := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hN16 : N = 16 := by simp [triangularNumber_succ] at hN; omega
    obtain ⟨ν, hν, hlp⟩ := exists_unrefinable_with_largestPart (N := N) (B := 8) {1, 2, 5, 8}
      (by decide) (by rw [hN16]; decide) (by decide) (by decide)
      (fun u v hu huv hvB huS hvS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huS hvS ⊢; omega)
    exact ⟨ν, hν, by omega⟩
  · have hTstep : triangularNumber (2 * k) = triangularNumber (2 * k - 1) + 2 * k := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, triangularNumber_succ]
      omega
    obtain ⟨ν, hν, hlp⟩ := exists_unrefinable_sdiff_one (N := N) (m := 2 * k - 1)
      (d := k) (x := 3 * k - 1) (B := 4 * k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨ν, hν, by omega⟩

private lemma exists_unrefinable_beating_odd_minus_two {k N : ℕ} (hk : 2 ≤ k)
    (hN : N = triangularNumber (2 * k + 1) + 4 * k) :
    ∃ ν : N.Partition, IsUnrefinable ν ∧ 4 * k < ν.largestPart := by
  obtain ⟨ν, hν, hlp⟩ := exists_unrefinable_sdiff_two (N := N) (m := 2 * k + 1)
    (d₁ := k + 1) (d₂ := 2 * k) (x := 3 * k) (B := 4 * k + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨ν, hν, by omega⟩

private lemma toFinset_parts_eq_of_missingParts_eq {N : ℕ} {q : N.Partition} (S : Finset ℕ)
    (hS : missingParts q = S) :
    q.parts.toFinset = Finset.Icc 1 q.largestPart \ S := by
  have hu := missingParts_union_toFinset_parts q
  have hd := disjoint_missingParts_toFinset_parts q
  ext z
  have hzu := Finset.ext_iff.mp hu z
  have hzd := Finset.disjoint_left.mp hd
  rw [hS] at hzu hzd
  simp only [Finset.mem_union, Finset.mem_sdiff] at hzu ⊢
  exact ⟨fun hz ↦ ⟨hzu.mp (Or.inr hz), fun hzS ↦ hzd hzS hz⟩,
    fun ⟨hzI, hzS⟩ ↦ (hzu.mpr hzI).resolve_left hzS⟩

/-- Every maximal unrefinable partition with fewer than `⌊λ_t / 2⌋` missing parts lies in
`\widehat{U}_{rep}` (`\widetilde{U} \ \bar{U} ⊆ \widehat{U}_{rep}`). -/
theorem diff_subset_repairedWidehatUSet :
    maximalUnrefinableSet \ maxMissingUnrefinableSet ⊆ repairedWidehatUSet := by
  rintro ⟨N, q⟩ ⟨hq_max_mem, hq_not_bar⟩
  rw [repairedWidehatUSet_def]
  rw [mem_maximalUnrefinableSet_iff] at hq_max_mem
  rw [mem_maxMissingUnrefinableSet_iff] at hq_not_bar
  dsimp only at hq_max_mem hq_not_bar
  obtain ⟨hq, hq_max⟩ := isMaximalUnrefinable_iff.mp hq_max_mem
  have hq_dist := (isUnrefinable_iff.mp hq).1
  have hm_le : (missingParts q).card ≤ q.largestPart / 2 := card_missingParts_le_half_largestPart hq
  have hm_ne : (missingParts q).card ≠ q.largestPart / 2 := fun heq ↦
    hq_not_bar (isMaxMissingUnrefinable_iff.mpr ⟨hq, heq⟩)
  obtain ⟨a, ha_def⟩ : ∃ a, a = q.largestPart - (missingParts q).card - 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by omega
  have hLa1 : a + 1 ≤ q.largestPart := by omega
  have hL2a : q.largestPart ≤ 2 * a := by omega
  have hw : triangularNumber a + q.largestPart ≤ N := by
    simpa [← ha_def] using weight_ge_of_mem_distincts hq_dist (by omega)
  have beat_contra : ¬ ∃ ν : N.Partition, IsUnrefinable ν ∧ q.largestPart < ν.largestPart := by
    rintro ⟨ν, hν, hlt⟩
    exact absurd (hq_max ν hν) (by omega)
  rcases eq_or_lt_of_le hw with hN_min | hN_gt
  · have hM_eq : missingParts q = Finset.Icc (a + 1) (q.largestPart - 1) := by
      have h0 : N = triangularNumber (q.largestPart - (missingParts q).card - 1) + q.largestPart :=
        by rw [← ha_def]; exact hN_min.symm
      have := (weight_eq_iff_missingParts_eq hq_dist (by omega)).mp h0
      rwa [show q.largestPart - (missingParts q).card = a + 1 by omega] at this
    have hparts_eq : q.parts.toFinset = Finset.Icc 1 a ∪ {q.largestPart} := by
      rw [toFinset_parts_eq_of_missingParts_eq _ hM_eq]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    rcases eq_or_lt_of_le hLa1 with hL_eq_a1 | hL_ge_a2
    · by_cases ha5 : a + 1 ≤ 5
      · refine Or.inl ⟨a + 1, by omega, ha5, ?_⟩
        rw [sigma_mk_distinct_eq_iff hq_dist (completePartition_mem_distincts (a + 1)),
          hparts_eq, toFinset_parts_completePartition]
        ext z
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
        omega
      · exfalso
        have hN_T : N = triangularNumber (a + 1) := by rw [triangularNumber_succ]; omega
        obtain ⟨ν, hν, hlp⟩ : ∃ ν : N.Partition, IsUnrefinable ν ∧
            ν.largestPart = 2 * (a + 1) - 4 :=
          hN_T.symm ▸ ⟨tildePi (a + 1) (by omega), tildePi_isUnrefinable (by omega),
            largestPart_tildePi (by omega)⟩
        exact beat_contra ⟨ν, hν, by omega⟩
    · have ha2 : 2 ≤ a := by omega
      by_cases hL2a_eq : q.largestPart = 2 * a
      · refine Or.inr (Or.inr (Or.inl ⟨a, ha2, ?_⟩))
        rw [sigma_mk_distinct_eq_iff hq_dist (doubleTailPartition_mem_distincts ha2),
          hparts_eq, hL2a_eq, toFinset_parts_doubleTailPartition]
      · by_cases hL2a1_eq : q.largestPart = 2 * a - 1
        · rcases Nat.mod_two_eq_zero_or_one a with ha_even | ha_odd
          · obtain ⟨k, hk_def⟩ : ∃ k, k = a / 2 + 1 := ⟨_, rfl⟩
            have hk3 : 3 ≤ k := by omega
            refine Or.inr (Or.inr (Or.inr ⟨k, hk3, ?_⟩))
            rw [sigma_mk_distinct_eq_iff hq_dist (oddTailPartition_mem_distincts hk3),
              hparts_eq, toFinset_parts_oddTailPartition, show a = 2 * k - 2 by omega]
            congr 2; omega
          · exfalso
            obtain ⟨k, hk_def⟩ : ∃ k, k = (a + 1) / 2 := ⟨_, rfl⟩
            obtain ⟨ν, hν, hlt⟩ := exists_unrefinable_beating_odd_minus_one (k := k) (N := N)
              (by omega) (by rw [show 2 * k - 1 = a by omega]; omega)
            exact beat_contra ⟨ν, hν, by omega⟩
        · by_cases hL2a2_eq : q.largestPart = 2 * a - 2
          · exfalso
            rcases Nat.mod_two_eq_zero_or_one a with ha_even | ha_odd
            · obtain ⟨k, hk_def⟩ : ∃ k, k = a / 2 := ⟨_, rfl⟩
              obtain ⟨ν, hν, hlt⟩ := exists_unrefinable_beating_even_minus_two (k := k) (N := N)
                (by omega) (by rw [show 2 * k = a by omega]; omega)
              exact beat_contra ⟨ν, hν, by omega⟩
            · obtain ⟨k, hk_def⟩ : ∃ k, k = a / 2 := ⟨_, rfl⟩
              obtain ⟨ν, hν, hlt⟩ := exists_unrefinable_beating_odd_minus_two (k := k) (N := N)
                (by omega) (by rw [show 2 * k + 1 = a by omega]; omega)
              exact beat_contra ⟨ν, hν, by omega⟩
          · exfalso
            have hTa1 : triangularNumber (a + 1) = triangularNumber a + (a + 1) :=
              triangularNumber_succ a
            obtain ⟨ν, hν, hge⟩ := exists_unrefinable_inter_triangular (n := a + 1)
              (r := q.largestPart - (a + 1)) (N := N) (by omega) (by omega) (by omega) (by omega)
            exact beat_contra ⟨ν, hν, by omega⟩
  · have hTa2 : triangularNumber (a + 2) = triangularNumber a + 2 * a + 3 := by
      rw [triangularNumber_succ, triangularNumber_succ]; omega
    rcases lt_trichotomy N (triangularNumber (a + 2)) with hN_lt | hN_eq | hN_gt2
    · exfalso
      obtain ⟨b, hb_def⟩ : ∃ b, b = N - triangularNumber a := ⟨_, rfl⟩
      have hN_b : triangularNumber a + b = N := by omega
      have hex : ∃ ν : (triangularNumber a + b).Partition, IsUnrefinable ν ∧ ν.largestPart = b :=
        ⟨prefixPlusOne a b (by omega),
          prefixPlusOne_isUnrefinable (by omega) (by omega),
          largestPart_prefixPlusOne (by omega)⟩
      obtain ⟨ν, hν, hlp⟩ := hN_b ▸ hex
      exact beat_contra ⟨ν, hν, by omega⟩
    · obtain ⟨n, hn_def⟩ : ∃ n, n = a + 2 := ⟨_, rfl⟩
      rw [← hn_def] at hN_eq
      by_cases hn6 : 6 ≤ n
      · obtain ⟨ν₀, hν₀, hlp₀⟩ : ∃ ν : N.Partition, IsUnrefinable ν ∧
            ν.largestPart = 2 * n - 4 :=
          hN_eq.symm ▸ ⟨tildePi n hn6, tildePi_isUnrefinable hn6, largestPart_tildePi hn6⟩
        have hL_ge : 2 * n - 4 ≤ q.largestPart := hlp₀ ▸ hq_max ν₀ hν₀
        have hL_eq : q.largestPart = 2 * n - 4 := by omega
        have hm_eq : (missingParts q).card = n - 3 := by omega
        have hdef3 : N = triangularNumber (q.largestPart - (missingParts q).card - 1) +
            q.largestPart + 3 := by
          rw [← hn_def] at hTa2
          rw [← ha_def]; omega
        have hsum3 := sum_missingParts_eq_of_weight_deficit (d := 3) hq_dist (by omega) hdef3
        rw [hL_eq, hm_eq, show 2 * n - 4 - (n - 3) = n - 1 by omega,
          show 2 * n - 4 - 1 = 2 * n - 5 by omega] at hsum3
        have hsub : missingParts q ⊆ Finset.Icc 1 (2 * n - 5) := by
          have hs := missingParts_subset_Icc_pred (q := q) (by omega)
          rwa [hL_eq, show 2 * n - 4 - 1 = 2 * n - 5 by omega] at hs
        obtain ⟨u, hu, v, hv, huv, hM⟩ := eq_insert_erase_of_sum_deficit_le_three (d := 3)
          hsub hm_eq (by omega) le_rfl (by simpa [show 2 * n - 5 + 1 - (n - 3) = n - 1 by omega]
            using hsum3)
        rw [Finset.mem_Icc] at hu hv
        have hcases : (u = n - 4 ∧ v = n - 1) ∨ (u = n - 3 ∧ v = n) ∨
            (u = n - 2 ∧ v = n + 1) := by omega
        rcases hcases with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩
        · exfalso
          have ha_m : n - 4 ∈ missingParts q := by rw [hM]; simp [hu1]
          have hb_m : n ∈ missingParts q := by
            rw [hM, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; right; omega
          exact pair_missing_contradiction hq (by omega) ha_m hb_m (by omega) (by omega)
        · exfalso
          have ha_m : n - 3 ∈ missingParts q := by rw [hM]; simp [hu2]
          have hb_m : n - 1 ∈ missingParts q := by
            rw [hM, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; right; omega
          exact pair_missing_contradiction hq (by omega) ha_m hb_m (by omega) (by omega)
        · refine Or.inr (Or.inl ⟨n, hn6, ?_⟩)
          rw [sigma_mk_distinct_eq_iff hq_dist (tildePi_mem_distincts hn6),
            toFinset_parts_eq_of_missingParts_eq _ hM,
            toFinset_parts_eq_of_missingParts_eq _ (missingParts_tildePi hn6),
            hL_eq, largestPart_tildePi]
          congr 1
          ext z
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc,
            Finset.mem_singleton, hu3, hv3]
          omega
      · exfalso
        have hmax_cp : ∀ q' : N.Partition, IsUnrefinable q' → q'.largestPart ≤ n := by
          have hcp : ∀ q' : (triangularNumber n).Partition, IsUnrefinable q' →
              q'.largestPart ≤ n := by
            intro q' hq'
            simpa using (isMaximalUnrefinable_iff.mp
              (completePartition_isMaximalUnrefinable (n := n) (by omega) (by omega))).2 q' hq'
          exact hN_eq.symm ▸ hcp
        obtain ⟨ν₀, hν₀, hlp₀⟩ : ∃ ν : N.Partition, IsUnrefinable ν ∧ ν.largestPart = n :=
          hN_eq.symm ▸ ⟨completePartition n, completePartition_isUnrefinable n,
            largestPart_completePartition n⟩
        have hL_eq_n : q.largestPart = n := le_antisymm (hmax_cp q hq) (hlp₀ ▸ hq_max ν₀ hν₀)
        have hm1 : (missingParts q).card = 1 := by omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hm1
        have hzpos := pos_of_mem_missingParts (hz ▸ Finset.mem_singleton_self z)
        have hsm := sum_missingParts_add_weight hq_dist
        rw [hL_eq_n, ← triangularNumber_def, hz, Finset.sum_singleton] at hsm
        omega
    · exfalso
      classical
      have hex : ∃ k, N ≤ triangularNumber k := by
        refine ⟨N, ?_⟩
        induction N with
        | zero => simp
        | succ j ih => rw [triangularNumber_succ]; omega
      obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
      have hk_le : N ≤ triangularNumber k := hk_def ▸ Nat.find_spec hex
      have hk_gt : a + 3 ≤ k := by
        by_contra hlt_k
        have hmono : triangularNumber k ≤ triangularNumber (a + 2) :=
          strictMono_triangularNumber.monotone (by omega)
        omega
      have hk_prev : triangularNumber (k - 1) < N := by
        by_contra hge
        push Not at hge
        exact Nat.find_min hex (m := k - 1) (by omega) hge
      rcases eq_or_lt_of_le hk_le with hN_Tk | hN_lt_Tk
      · by_cases hk6 : 6 ≤ k
        · obtain ⟨ν, hν, hlp⟩ : ∃ ν : N.Partition, IsUnrefinable ν ∧
              ν.largestPart = 2 * k - 4 :=
            hN_Tk.symm ▸ ⟨tildePi k hk6, tildePi_isUnrefinable hk6, largestPart_tildePi hk6⟩
          exact beat_contra ⟨ν, hν, by omega⟩
        · obtain ⟨ν, hν, hlp⟩ : ∃ ν : N.Partition, IsUnrefinable ν ∧ ν.largestPart = k :=
            hN_Tk.symm ▸ ⟨completePartition k, completePartition_isUnrefinable k,
              largestPart_completePartition k⟩
          exact beat_contra ⟨ν, hν, by omega⟩
      · have hTk_step : triangularNumber k = triangularNumber (k - 1) + k := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, triangularNumber_succ]
          omega
        obtain ⟨ν, hν, hge⟩ := exists_unrefinable_inter_triangular (n := k - 1)
          (r := N - triangularNumber (k - 1)) (N := N) (by omega) (by omega) (by omega) (by omega)
        exact beat_contra ⟨ν, hν, by omega⟩

/-- Exact characterization of maximal unrefinable partitions with fewer than `⌊λ_t / 2⌋` missing
parts: `\widetilde{U} \ \bar{U} = \widehat{U}_{rep}`. -/
theorem maximalUnrefinableSet_diff_maxMissingUnrefinableSet_eq :
    maximalUnrefinableSet \ maxMissingUnrefinableSet = repairedWidehatUSet :=
  Set.Subset.antisymm diff_subset_repairedWidehatUSet repairedWidehatUSet_subset_diff

/-- Repaired inclusion: every maximal unrefinable partition outside `\widehat{U}_{rep}` attains
the maximum number `⌊λ_t / 2⌋` of missing parts (`(\widetilde{U} \ \widehat{U}_{rep}) ⊆ \bar{U}`).
-/
theorem maximalUnrefinableSet_diff_repairedWidehatUSet_subset :
    maximalUnrefinableSet \ repairedWidehatUSet ⊆ maxMissingUnrefinableSet := by
  intro x ⟨hx_max, hx_not_rep⟩
  by_contra hx_not_bar
  exact hx_not_rep (diff_subset_repairedWidehatUSet ⟨hx_max, hx_not_bar⟩)

/-- Infinite even-parameter counterexample family to the unamended inclusion: for every `k ≥ 2`,
`(1, ..., 2k - 2, 4k - 4)` of weight `T_{2k, 3}` (including `(1, 2, 4)` at `k = 2`) belongs to
`\widetilde{U} \ (\widehat{U} ∪ \bar{U})`. -/
theorem doubleTailPartition_even_counterexample {k : ℕ} (hk : 2 ≤ k) :
    (⟨_, doubleTailPartition (2 * k - 2) (by omega)⟩ : Σ N : ℕ, N.Partition) ∈
      maximalUnrefinableSet \ (widehatUSet ∪ maxMissingUnrefinableSet) := by
  have hmem_rep : (⟨_, doubleTailPartition (2 * k - 2) (by omega)⟩ : Σ N : ℕ, N.Partition) ∈
      repairedWidehatUSet := by
    rw [repairedWidehatUSet_def]
    exact Or.inr (Or.inr (Or.inl ⟨2 * k - 2, by omega, rfl⟩))
  obtain ⟨hmax, hnot_bar⟩ := repairedWidehatUSet_subset_diff hmem_rep
  refine ⟨hmax, fun hunion ↦ hunion.elim (fun hhat ↦ ?_) hnot_bar⟩
  rw [widehatUSet_def] at hhat
  rcases hhat with ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨n, hn, heq⟩
  · have hlp := congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.largestPart) heq
    simp only [largestPart_doubleTailPartition] at hlp; omega
  · have hlp := congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.largestPart) heq
    simp only [largestPart_doubleTailPartition, largestPart_oddTailPartition] at hlp; omega
  · have hlp := congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.largestPart) heq
    have hw := congrArg Sigma.fst heq
    simp only [largestPart_doubleTailPartition, largestPart_tildePi] at hlp
    have hn_eq : n = 2 * k := by omega
    dsimp only at hw
    rw [show 2 * k - 2 + 2 = 2 * k by omega, hn_eq, nearTriangularNumber_def] at hw
    have hT6 : 21 ≤ triangularNumber (2 * k) := by
      have : triangularNumber 6 ≤ triangularNumber (2 * k) :=
        strictMono_triangularNumber.monotone (by omega)
      have h6 : triangularNumber 6 = 21 := by simp [triangularNumber_succ]
      omega
    omega

/-- Small-weight counterexample `(1, 2, 3, 6)` at `N = 12` (`m = 3` of `doubleTailPartition`) to
the unamended inclusion. -/
theorem doubleTailPartition_three_counterexample :
    (⟨_, doubleTailPartition 3 (by decide)⟩ : Σ N : ℕ, N.Partition) ∈
      maximalUnrefinableSet \ (widehatUSet ∪ maxMissingUnrefinableSet) := by
  obtain ⟨hmax, hnot_bar⟩ := repairedWidehatUSet_subset_diff
    (by rw [repairedWidehatUSet_def]; exact Or.inr (Or.inr (Or.inl ⟨3, by decide, rfl⟩)))
  refine ⟨hmax, fun hunion ↦ hunion.elim (fun hhat ↦ ?_) hnot_bar⟩
  have hlp_ge : ∀ z ∈ widehatUSet, 8 ≤ z.2.largestPart := by
    intro z hz
    rw [widehatUSet_def] at hz
    rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [largestPart_doubleTailPartition]; omega
    · rw [largestPart_oddTailPartition]; omega
    · rw [largestPart_tildePi]; omega
  have h8 := hlp_ge _ hhat
  simp only [largestPart_doubleTailPartition] at h8
  omega

/-- The unamended inclusion `(\widetilde{U} \ \widehat{U}) ⊆ \bar{U}` does not hold. -/
theorem not_maximalUnrefinableSet_diff_widehatUSet_subset :
    ¬ (maximalUnrefinableSet \ widehatUSet ⊆ maxMissingUnrefinableSet) := by
  intro hsub
  obtain ⟨hmax, hnot⟩ := doubleTailPartition_even_counterexample (k := 2) le_rfl
  exact hnot (Or.inr (hsub ⟨hmax, fun hh ↦ hnot (Or.inl hh)⟩))

/-- Small-weight complete-partition counterexamples `π_n` (`2 ≤ n ≤ 5`) to the unamended
inclusion. -/
theorem completePartition_counterexample {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    (⟨_, completePartition n⟩ : Σ N : ℕ, N.Partition) ∈
      maximalUnrefinableSet \ (widehatUSet ∪ maxMissingUnrefinableSet) := by
  obtain ⟨hmax, hnot_bar⟩ := repairedWidehatUSet_subset_diff
    (by rw [repairedWidehatUSet_def]; exact Or.inl ⟨n, hn2, hn5, rfl⟩)
  refine ⟨hmax, fun hunion ↦ hunion.elim (fun hhat ↦ ?_) hnot_bar⟩
  have hmc : ∀ z ∈ widehatUSet, 3 ≤ (missingParts z.2).card := by
    intro z hz
    rw [widehatUSet_def] at hz
    rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [card_missingParts_doubleTailPartition]; omega
    · rw [card_missingParts_oddTailPartition]; omega
    · rw [card_missingParts_tildePi]; omega
  have h0 := hmc _ hhat
  simp only [missingParts_completePartition, Finset.card_empty] at h0
  omega

/-- Small-weight counterexample `(1, 2, 3, 4, 7)` at `N = 17` (`k = 3` of `oddTailPartition`) to
the unamended inclusion. -/
theorem oddTailPartition_three_counterexample :
    (⟨_, oddTailPartition 3 le_rfl⟩ : Σ N : ℕ, N.Partition) ∈
      maximalUnrefinableSet \ (widehatUSet ∪ maxMissingUnrefinableSet) := by
  obtain ⟨hmax, hnot_bar⟩ := repairedWidehatUSet_subset_diff
    (by rw [repairedWidehatUSet_def]; exact Or.inr (Or.inr (Or.inr ⟨3, le_rfl, rfl⟩)))
  refine ⟨hmax, fun hunion ↦ hunion.elim (fun hhat ↦ ?_) hnot_bar⟩
  have hlp_ge : ∀ z ∈ widehatUSet, 8 ≤ z.2.largestPart := by
    intro z hz
    rw [widehatUSet_def] at hz
    rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [largestPart_doubleTailPartition]; omega
    · rw [largestPart_oddTailPartition]; omega
    · rw [largestPart_tildePi]; omega
  have h8 := hlp_ge _ hhat
  simp only [largestPart_oddTailPartition] at h8
  omega

end ClassificationAndCounterexamples

end Papers.arxiv_2601_10227
