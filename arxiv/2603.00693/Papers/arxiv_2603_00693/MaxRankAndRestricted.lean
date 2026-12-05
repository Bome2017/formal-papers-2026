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

public import Papers.arxiv_2603_00693.Generalizations

import Mathlib.Data.Fintype.Perm

/-!
# Maximum-Rank Enumeration (`MFR_n(m)`) and `k`-Restricted Fubini Rankings (`RFR_n(k)`)

This module formalizes Sections 5.3 and 5.4 (`arXiv:2603.00693v1`, L1311–L1346):
1. Fubini rankings with fixed maximum rank `MFR_n(m)` (`Papers.arxiv_2603_00693.mfrSet`) and the
   exact enumeration `|(mfrSet n m)| = n.choose (n - m + 1) * Nat.orderedBell (m - 1)` for
   `1 ≤ m ≤ n` (`Papers.arxiv_2603_00693.card_mfrSet`,
   `Papers.arxiv_2603_00693.sum_card_mfrSet`);
2. `k`-restricted Fubini rankings `RFR_n(k)` (`Papers.arxiv_2603_00693.rfrSet`), vanishing above
   `n / 2` (`Papers.arxiv_2603_00693.rfrSet_eq_empty_of_div_lt`), the zero-tie permutation
   characterization (`Papers.arxiv_2603_00693.rfrSet_zero_eq_perms`), and the sharp partition
   `⋃ k ∈ Finset.range (n / 2 + 1), rfrSet n k = fubiniRankings n`
   (`Papers.arxiv_2603_00693.biUnion_range_rfrSet`,
   `Papers.arxiv_2603_00693.sum_card_rfrSet`).

## Main declarations

- `Papers.arxiv_2603_00693.mfrSet`, `Papers.arxiv_2603_00693.card_mfrSet`,
  `Papers.arxiv_2603_00693.biUnion_Icc_mfrSet`,
  `Papers.arxiv_2603_00693.sum_card_mfrSet`, `Papers.arxiv_2603_00693.mfrSet_witness_fin3`:
  fixed-maximum-rank Fubini rankings and exact enumeration (`Section 5.3 Lemma`).
- `Papers.arxiv_2603_00693.rfrSet`,
  `Papers.arxiv_2603_00693.mem_rfrSet_iff_card_filter_gt_one`,
  `Papers.arxiv_2603_00693.rfrSet_zero_eq_perms`,
  `Papers.arxiv_2603_00693.rfrSet_eq_empty_of_div_lt`,
  `Papers.arxiv_2603_00693.biUnion_range_rfrSet`,
  `Papers.arxiv_2603_00693.sum_card_rfrSet`, `Papers.arxiv_2603_00693.rfrSet_witness_fin3`:
  `k`-restricted Fubini rankings and sharp union identity (`Section 5.4`).

## Source correspondence

- `Final.tex` (Section 5, `arXiv:2603.00693v1`):
  - Section 5.3 (L1311–L1337), Lemma: `mfrSet`, `card_mfrSet`, `sum_card_mfrSet`.
  - Section 5.4 (L1339–L1346): `rfrSet`, `rfrSet_zero_eq_perms`,
    `rfrSet_eq_empty_of_div_lt`, `biUnion_range_rfrSet`.

## Formalization Notes

Discrepancies in Section 5.3's proof (L1327–L1328) and Section 5.4's union index range
(L1339, L1346) are documented with compiling counterexamples and sharp repairs in
`ExamplesAndErrata.lean` and `README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Fubini rankings with fixed maximum rank (`Section 5.3`) -/

/-- The finset `MFR_n(m)` of Fubini rankings of length `n` whose maximum rank (in 1-indexed
convention `(α i : ℕ) + 1`) equals `m`. -/
def mfrSet (n m : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter fun α ↦
    (∃ i : Fin n, (α i : ℕ) + 1 = m) ∧ ∀ i : Fin n, (α i : ℕ) + 1 ≤ m

/-- Definitional unfolding of `mfrSet`. -/
theorem mfrSet_def (n m : ℕ) :
    mfrSet n m = (fubiniRankings n).filter fun α ↦
      (∃ i : Fin n, (α i : ℕ) + 1 = m) ∧ ∀ i : Fin n, (α i : ℕ) + 1 ≤ m :=
  rfl

/-- Membership characterization for `mfrSet`. -/
@[simp, grind =]
theorem mem_mfrSet {n m : ℕ} {α : Fin n → Fin n} :
    α ∈ mfrSet n m ↔
      IsFubiniRanking α ∧ (∃ i : Fin n, (α i : ℕ) + 1 = m) ∧ ∀ i : Fin n, (α i : ℕ) + 1 ≤ m := by
  simp [mfrSet_def]

/-- Inclusion of `mfrSet n m` into `fubiniRankings n`. -/
theorem mfrSet_subset_fubiniRankings (n m : ℕ) : mfrSet n m ⊆ fubiniRankings n := by
  intro α hα
  exact mem_fubiniRankings.mpr (mem_mfrSet.mp hα).1

/-- No Fubini ranking has 1-indexed maximum rank `0`. -/
theorem mfrSet_eq_empty_of_zero (n : ℕ) : mfrSet n 0 = ∅ := by
  ext α
  simp only [mem_mfrSet, Finset.notMem_empty, iff_false, not_and]
  rintro _ ⟨i, hi⟩
  omega

/-- No Fubini ranking of length `n` has 1-indexed maximum rank strictly greater than `n`. -/
theorem mfrSet_eq_empty_of_lt {n m : ℕ} (hm : n < m) : mfrSet n m = ∅ := by
  ext α
  simp only [mem_mfrSet, Finset.notMem_empty, iff_false, not_and]
  rintro _ ⟨i, hi⟩
  have hi_lt := (α i).isLt
  omega

/-- Distinct maximum ranks produce disjoint sets `mfrSet n m₁` and `mfrSet n m₂`. -/
theorem pairwiseDisjoint_mfrSet (n : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (mfrSet n) := by
  intro m₁ _ m₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro α h1 h2
  obtain ⟨_, ⟨i₁, hi₁⟩, hle₁⟩ := mem_mfrSet.mp h1
  obtain ⟨_, ⟨i₂, hi₂⟩, hle₂⟩ := mem_mfrSet.mp h2
  have h1' := hle₁ i₂
  have h2' := hle₂ i₁
  omega

private lemma card_sdiff_of_card_eq {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    (Finset.univ \ S).card = n - k := by
  have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) S
  rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hS] at h
  omega

private lemma card_mfrSet_fiber {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (S : Finset (Fin n)) (hS : S.card = n - m + 1) :
    ((mfrSet n m).filter fun α ↦
        Finset.univ.filter (fun c : Fin n ↦ α c = ⟨m - 1, by omega⟩) = S).card =
      (fubiniRankings (m - 1)).card := by
  let rMax : Fin n := ⟨m - 1, by omega⟩
  have hcomp_card : (Finset.univ \ S).card = m - 1 := by
    have h := card_sdiff_of_card_eq (n := n) (k := n - m + 1) hS
    omega
  let iso := (Finset.univ \ S).orderIsoOfFin hcomp_card
  let e : Fin (m - 1) ≃ {c : Fin n // c ∉ S} :=
    { toFun := fun t ↦ ⟨(iso t).1, (Finset.mem_sdiff.mp (iso t).2).2⟩
      invFun := fun y ↦ iso.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      left_inv := fun t ↦ iso.symm_apply_apply t
      right_inv := fun y ↦ by
        apply Subtype.ext
        change (iso (iso.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩⟩)).1 = y.1
        rw [iso.apply_symm_apply] }
  symm
  refine Finset.card_bij
    (fun β _ c ↦
      if hc : c ∈ S then rMax
      else ⟨(β (e.symm ⟨c, hc⟩) : ℕ), by have hb := (β (e.symm ⟨c, hc⟩)).isLt; omega⟩)
    (fun β hβ ↦ ?_)
    (fun β₁ _ β₂ _ heq ↦ ?_)
    (fun α hα ↦ ?_)
  · set α : Fin n → Fin n := fun c ↦
      if hc : c ∈ S then rMax
      else ⟨(β (e.symm ⟨c, hc⟩) : ℕ), by have hb := (β (e.symm ⟨c, hc⟩)).isLt; omega⟩
    have hβ_fub : IsFubiniRanking β := mem_fubiniRankings.mp hβ
    have hmax_filter : (Finset.univ.filter fun c : Fin n ↦ α c = rMax) = S := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c ∈ S
      · simp [α, hc]
      · simp only [α, hc, ↓reduceDIte, Fin.ext_iff, rMax]
        have hb := (β (e.symm ⟨c, hc⟩)).isLt
        exact ⟨fun h ↦ by omega, False.elim⟩
    have hlt_filter : (Finset.univ.filter fun c : Fin n ↦ α c < rMax) = Finset.univ \ S := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hc : c ∈ S
      · simp [α, hc]
      · simp only [α, hc, ↓reduceDIte, Fin.lt_def, rMax]
        exact ⟨fun _ ↦ False.elim, fun _ ↦ (β (e.symm ⟨c, hc⟩)).isLt⟩
    have hα_fub : IsFubiniRanking α := by
      rw [isFubiniRanking_iff_eq_card_lt]
      intro c
      by_cases hc : c ∈ S
      · simp only [α, hc, ↓reduceDIte, hlt_filter, hcomp_card, rMax]
      · have heq_sub : (Finset.univ.filter fun c' : Fin n ↦ α c' < α c).card =
            (Finset.univ.filter fun t' : Fin (m - 1) ↦ β t' < β (e.symm ⟨c, hc⟩)).card := by
          refine Finset.card_bij
            (fun c' hc' ↦ e.symm ⟨c', by
              intro hc'S
              have hlt' := (Finset.mem_filter.mp hc').2
              have hαc' : α c' = rMax := by simp [α, hc'S]
              rw [hαc'] at hlt'
              simp only [α, hc, ↓reduceDIte, Fin.lt_def, rMax] at hlt'
              have hb := (β (e.symm ⟨c, hc⟩)).isLt
              omega⟩)
            (fun c' hc' ↦ by
              have hc'n : c' ∉ S := by
                intro hc'S
                have hlt' := (Finset.mem_filter.mp hc').2
                simp only [α, hc'S, hc, ↓reduceDIte, Fin.lt_def, rMax] at hlt'
                have hb := (β (e.symm ⟨c, hc⟩)).isLt
                omega
              have hlt' := (Finset.mem_filter.mp hc').2
              simp only [α, hc'n, hc, ↓reduceDIte, Fin.lt_def] at hlt'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hlt'⟩)
            (fun c₁ hc₁ c₂ hc₂ heq_t ↦
              congrArg Subtype.val (e.symm.injective heq_t))
            (fun t' ht' ↦ ⟨(e t').1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have ht'_lt := (Finset.mem_filter.mp ht').2
              have he_not : (e t').1 ∉ S := (e t').2
              simp only [α, he_not, hc, ↓reduceDIte, Fin.lt_def]
              have he_sym : e.symm ⟨(e t').1, he_not⟩ = t' := by
                have : (⟨(e t').1, he_not⟩ : {y : Fin n // y ∉ S}) = e t' := Subtype.ext rfl
                rw [this, e.symm_apply_apply]
              rw [he_sym]
              exact Fin.lt_def.mp ht'_lt⟩, by
              have he_not : (e t').1 ∉ S := (e t').2
              have : (⟨(e t').1, he_not⟩ : {y : Fin n // y ∉ S}) = e t' := Subtype.ext rfl
              rw [this, e.symm_apply_apply]⟩)
        rw [heq_sub, ← (isFubiniRanking_iff_eq_card_lt β).mp hβ_fub (e.symm ⟨c, hc⟩)]
        simp [α, hc]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hS_ne
    have hmax_ex : ∃ i : Fin n, (α i : ℕ) + 1 = m := ⟨i₀, by simp [α, hi₀, rMax]; omega⟩
    have hmax_le : ∀ i : Fin n, (α i : ℕ) + 1 ≤ m := by
      intro i
      by_cases hi : i ∈ S
      · simp [α, hi, rMax]; omega
      · have hb := (β (e.symm ⟨i, hi⟩)).isLt
        simp [α, hi]; omega
    exact Finset.mem_filter.mpr ⟨mem_mfrSet.mpr ⟨hα_fub, hmax_ex, hmax_le⟩, hmax_filter⟩
  · ext t : 1
    have ht_not : (e t).1 ∉ S := (e t).2
    have hcon := congrFun heq (e t).1
    simp only [ht_not, ↓reduceDIte, Fin.ext_iff] at hcon
    have he_sym : e.symm ⟨(e t).1, ht_not⟩ = t := by
      have : (⟨(e t).1, ht_not⟩ : {y : Fin n // y ∉ S}) = e t := Subtype.ext rfl
      rw [this, e.symm_apply_apply]
    rw [he_sym] at hcon
    exact Fin.ext hcon
  · obtain ⟨hα_mfr, hmax_eq⟩ := Finset.mem_filter.mp hα
    obtain ⟨hα_fub, _, hα_le⟩ := mem_mfrSet.mp hα_mfr
    have hlt_S : ∀ t : Fin (m - 1), (α (e t).1 : ℕ) < m - 1 := by
      intro t
      have hle_m : (α (e t).1 : ℕ) ≤ m - 1 := by have h := hα_le (e t).1; omega
      have hne_m : α (e t).1 ≠ rMax := fun heq ↦ by
        have hmem : (e t).1 ∈ Finset.univ.filter fun c : Fin n ↦ α c = rMax :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [hmax_eq] at hmem
        exact (e t).2 hmem
      have hne_val : (α (e t).1 : ℕ) ≠ m - 1 := fun hv ↦ hne_m (Fin.ext hv)
      omega
    let β : Fin (m - 1) → Fin (m - 1) := fun t ↦ ⟨(α (e t).1 : ℕ), hlt_S t⟩
    have hβ_fub : IsFubiniRanking β := by
      rw [isFubiniRanking_iff_eq_card_lt]
      intro t
      have hchar := (isFubiniRanking_iff_eq_card_lt α).mp hα_fub (e t).1
      have hbij : (Finset.univ.filter fun t' : Fin (m - 1) ↦ β t' < β t).card =
          (Finset.univ.filter fun c' : Fin n ↦ α c' < α (e t).1).card := by
        refine Finset.card_bij (fun t' _ ↦ (e t').1)
          (fun t' ht' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_filter.mp ht').2)⟩)
          (fun _ _ _ _ heq ↦ e.injective (Subtype.ext heq))
          (fun c' hc' ↦ by
            have hlt' := (Finset.mem_filter.mp hc').2
            have hc'_not : c' ∉ S := by
              intro hc'S
              rw [← hmax_eq] at hc'S
              have hc'_eq : α c' = rMax := (Finset.mem_filter.mp hc'S).2
              rw [hc'_eq] at hlt'
              exact not_lt_of_ge (Fin.le_def.mpr (hlt_S t).le) hlt'
            refine ⟨e.symm ⟨c', hc'_not⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have he_val : (e (e.symm ⟨c', hc'_not⟩)).1 = c' :=
                congrArg Subtype.val (e.apply_symm_apply ⟨c', hc'_not⟩)
              rw [Fin.lt_def]
              dsimp only [β]
              rw [he_val]
              exact Fin.lt_def.mp hlt'
            · exact congrArg Subtype.val (e.apply_symm_apply ⟨c', hc'_not⟩))
      dsimp only [β]
      rw [hbij, ← hchar]
    refine ⟨β, mem_fubiniRankings.mpr hβ_fub, ?_⟩
    ext c : 1
    by_cases hc : c ∈ S
    · simp only [hc, ↓reduceDIte]
      rw [← hmax_eq] at hc
      exact (Finset.mem_filter.mp hc).2.symm
    · simp only [hc, ↓reduceDIte]
      apply Fin.ext
      dsimp only [β]
      exact congrArg (fun x : Fin n ↦ (α x : ℕ)) (congrArg Subtype.val (e.apply_symm_apply _))

/-- **Section 5.3 Lemma** (`arXiv:2603.00693v1`, L1317–L1321): for every `1 ≤ m ≤ n`,
the number of Fubini rankings of length `n` with maximum 1-indexed rank `m` equals
`n.choose (n - m + 1) * Nat.orderedBell (m - 1)`. -/
theorem card_mfrSet {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (mfrSet n m).card = n.choose (n - m + 1) * Nat.orderedBell (m - 1) := by
  let rMax : Fin n := ⟨m - 1, by omega⟩
  have hmaps : ∀ α ∈ mfrSet n m,
      (Finset.univ.filter fun c : Fin n ↦ α c = rMax) ∈
        (Finset.univ : Finset (Fin n)).powersetCard (n - m + 1) := by
    intro α hα
    obtain ⟨hα_fub, ⟨i₀, hi₀⟩, hle⟩ := mem_mfrSet.mp hα
    have hi₀_eq : α i₀ = rMax := Fin.ext (by dsimp [rMax]; omega)
    have hlt_card : (Finset.univ.filter fun c : Fin n ↦ α c < rMax).card = m - 1 := by
      have hchar := (isFubiniRanking_iff_eq_card_lt α).mp hα_fub i₀
      rw [hi₀_eq] at hchar
      simpa [rMax] using hchar.symm
    have hsplit : (Finset.univ.filter fun c : Fin n ↦ α c < rMax) ∪
        (Finset.univ.filter fun c : Fin n ↦ α c = rMax) = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hcm : (α c : ℕ) ≤ m - 1 := by have h := hle c; omega
      rcases lt_or_eq_of_le hcm with hlt | heq
      · exact Or.inl (Fin.lt_def.mpr hlt)
      · exact Or.inr (Fin.ext heq)
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin n ↦ α c < rMax)
        (Finset.univ.filter fun c : Fin n ↦ α c = rMax) := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact lt_irrefl rMax ((Finset.mem_filter.mp hc₂).2 ▸ (Finset.mem_filter.mp hc₁).2)
    have hsum := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, hlt_card, Finset.card_univ, Fintype.card_fin] at hsum
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hcongr :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m + 1),
          ((mfrSet n m).filter fun α ↦
            (Finset.univ.filter fun c : Fin n ↦ α c = rMax) = S).card =
        ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m + 1),
          (fubiniRankings (m - 1)).card :=
    Finset.sum_congr rfl fun S hS ↦
      card_mfrSet_fiber hm1 hmn S (Finset.mem_powersetCard.mp hS).2
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, card_fubiniRankings (m - 1)]

/-- For `1 ≤ n`, `fubiniRankings n` decomposes as the disjoint union of `mfrSet n m` for
`m ∈ Finset.Icc 1 n`. -/
theorem biUnion_Icc_mfrSet {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).biUnion (mfrSet n) = fubiniRankings n := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_mfrSet, mem_fubiniRankings]
  constructor
  · rintro ⟨m, _, hFub, _⟩
    exact hFub
  · intro hFub
    let S : Finset ℕ := Finset.univ.image fun i : Fin n ↦ (α i : ℕ) + 1
    have hSne : S.Nonempty :=
      ⟨(α ⟨0, hn⟩ : ℕ) + 1, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    let m := S.max' hSne
    have hm_mem := Finset.max'_mem S hSne
    rcases Finset.mem_image.mp hm_mem with ⟨i₀, _, hi₀⟩
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmn : m ≤ n := by have h := (α i₀).isLt; dsimp [m]; omega
    refine ⟨m, ⟨hm1, hmn⟩, hFub, ⟨i₀, hi₀⟩, fun i ↦ ?_⟩
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- Summing `|(mfrSet n m)|` over `m ∈ Finset.Icc 1 n` recovers `Nat.orderedBell n` (`1 ≤ n`). -/
theorem sum_card_mfrSet {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (mfrSet n m).card = Nat.orderedBell n := by
  rw [← card_fubiniRankings n, ← biUnion_Icc_mfrSet hn, Finset.card_biUnion]
  intro m₁ _ m₂ _ hne
  exact pairwiseDisjoint_mfrSet n (Set.mem_univ m₁) (Set.mem_univ m₂) hne

/-- Section 5.3 witness for `n = 3`:
`|(mfrSet 3 1)| = 1`, `|(mfrSet 3 2)| = 3`, `|(mfrSet 3 3)| = 9`, summing to `13`. -/
theorem mfrSet_witness_fin3 :
    (mfrSet 3 1).card = 1 ∧ (mfrSet 3 2).card = 3 ∧ (mfrSet 3 3).card = 9 ∧
      (mfrSet 3 1).card + (mfrSet 3 2).card + (mfrSet 3 3).card = 13 := by
  have h1 : (mfrSet 3 1).card = 1 := by
    rw [card_mfrSet (by decide) (by decide), ← card_fubiniRankings 0]
    decide
  have h2 : (mfrSet 3 2).card = 3 := by
    rw [card_mfrSet (by decide) (by decide), ← card_fubiniRankings 1]
    decide
  have h3 : (mfrSet 3 3).card = 9 := by
    rw [card_mfrSet (by decide) (by decide), ← card_fubiniRankings 2]
    decide
  exact ⟨h1, h2, h3, by omega⟩

/-! ### `k`-restricted Fubini rankings (`Section 5.4`) -/

/-- The finset `RFR_n(k)` of Fubini rankings of length `n` having *exactly* `k` ties of size
strictly greater than `1` in `orderedPartitionOfFubini α`. -/
def rfrSet (n k : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter fun α ↦
    ((orderedPartitionOfFubini α).filter fun B ↦ 1 < B.card).length = k

/-- Definitional unfolding of `rfrSet`. -/
theorem rfrSet_def (n k : ℕ) :
    rfrSet n k = (fubiniRankings n).filter fun α ↦
      ((orderedPartitionOfFubini α).filter fun B ↦ 1 < B.card).length = k :=
  rfl

/-- Membership characterization for `rfrSet`. -/
@[simp, grind =]
theorem mem_rfrSet {n k : ℕ} {α : Fin n → Fin n} :
    α ∈ rfrSet n k ↔
      IsFubiniRanking α ∧ ((orderedPartitionOfFubini α).filter fun B ↦ 1 < B.card).length = k := by
  simp [rfrSet_def]

/-- Inclusion of `rfrSet n k` into `fubiniRankings n`. -/
theorem rfrSet_subset_fubiniRankings (n k : ℕ) : rfrSet n k ⊆ fubiniRankings n := by
  intro α hα
  exact mem_fubiniRankings.mpr (mem_rfrSet.mp hα).1

/-- Membership in `rfrSet n k` in terms of `orderedPartitionOfFubini α` viewed as a finset. -/
theorem mem_rfrSet_iff_toFinset_card {n k : ℕ} {α : Fin n → Fin n} :
    α ∈ rfrSet n k ↔
      IsFubiniRanking α ∧
        ((orderedPartitionOfFubini α).toFinset.filter fun B ↦ 1 < B.card).card = k := by
  rw [mem_rfrSet]
  refine and_congr_right fun _ ↦ ?_
  have hnd : (orderedPartitionOfFubini α).Nodup := by
    have hpw := (orderedPartitionOfFubini_isOrderedPartition α).2.1
    have hne := (orderedPartitionOfFubini_isOrderedPartition α).1
    refine hpw.imp_of_mem fun {A B} hA _ hdisj heq ↦ ?_
    subst heq
    obtain ⟨x, hx⟩ := hne A hA
    exact Finset.disjoint_left.mp hdisj hx hx
  have hfilt_eq :
      ((orderedPartitionOfFubini α).toFinset.filter fun B ↦ 1 < B.card) =
        ((orderedPartitionOfFubini α).filter fun B ↦ 1 < B.card).toFinset := by
    ext B
    simp
  rw [hfilt_eq, List.toFinset_card_of_nodup (hnd.filter _)]

/-- Membership in `rfrSet n k` in terms of ranks `r : Fin n` with multiplicity `> 1`. -/
theorem mem_rfrSet_iff_card_filter_gt_one {n k : ℕ} {α : Fin n → Fin n} :
    α ∈ rfrSet n k ↔
      IsFubiniRanking α ∧ (Finset.univ.filter fun r : Fin n ↦ 1 < prefCount α r).card = k := by
  rw [mem_rfrSet]
  refine and_congr_right fun _ ↦ ?_
  rw [orderedPartitionOfFubini_def, List.filter_map, List.length_map]
  have hnd : ((distinctRanksList α).filter
      ((fun B : Finset (Fin n) ↦ decide (1 < B.card)) ∘
        fun r ↦ Finset.univ.filter fun i : Fin n ↦ α i = r)).Nodup :=
    (nodup_distinctRanksList α).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  suffices hfin : ((distinctRanksList α).filter
      ((fun B : Finset (Fin n) ↦ decide (1 < B.card)) ∘
        fun r ↦ Finset.univ.filter fun i : Fin n ↦ α i = r)).toFinset =
      Finset.univ.filter fun r : Fin n ↦ 1 < prefCount α r by
    rw [hfin]
  ext r
  simp only [List.mem_toFinset, List.mem_filter, Function.comp_apply,
    mem_distinctRanksList, ← prefCount_def, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ of_decide_eq_true h.2, fun h ↦ ⟨by omega, decide_eq_true h⟩⟩

/-- `rfrSet n 0` consists precisely of the permutations of `Fin n`. -/
theorem rfrSet_zero_eq_perms (n : ℕ) :
    rfrSet n 0 = Finset.univ.filter fun α : Fin n → Fin n ↦ ∃ π : Equiv.Perm (Fin n), α = π := by
  ext α
  rw [mem_rfrSet_iff_card_filter_gt_one, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    true_implies]
  constructor
  · rintro ⟨_, hall⟩
    have hinj : Function.Injective α := by
      intro i j hij
      by_contra hne
      have hgt : 1 < prefCount α (α i) := by
        rw [prefCount_def]
        have hsub : ({i, j} : Finset (Fin n)) ⊆
            Finset.univ.filter fun c : Fin n ↦ α c = α i := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp hc]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
        have h2 := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
        omega
      exact hall hgt
    exact ⟨Equiv.ofBijective α (Finite.injective_iff_bijective.mp hinj), rfl⟩
  · rintro ⟨π, rfl⟩
    refine ⟨isFubiniRanking_of_perm π, fun r hlt ↦ ?_⟩
    have hcard : prefCount (π : Fin n → Fin n) r = 1 := by
      rw [prefCount_def]
      have hset : (Finset.univ.filter fun c : Fin n ↦ π c = r) = {π.symm r} := by
        ext c; simp [Equiv.eq_symm_apply]
      rw [hset, Finset.card_singleton]
    omega

/-- There are `n!` Fubini rankings of length `n` with zero ties (`|(rfrSet n 0)| = n!`). -/
theorem card_rfrSet_zero (n : ℕ) : (rfrSet n 0).card = n.factorial := by
  rw [rfrSet_zero_eq_perms n]
  have heq : (Finset.univ.filter fun α : Fin n → Fin n ↦ ∃ π : Equiv.Perm (Fin n), α = π) =
      bFubiniRankings n n := (bFubiniRankings_of_le le_rfl).symm
  rw [heq, card_bFubiniRankings_of_le le_rfl]

/-- Every tie block of size `> 1` contains at least `2` competitors, so `rfrSet n k = ∅`
whenever `n / 2 < k`. -/
theorem rfrSet_eq_empty_of_div_lt {n k : ℕ} (hk : n / 2 < k) : rfrSet n k = ∅ := by
  ext α
  simp only [mem_rfrSet_iff_card_filter_gt_one, Finset.notMem_empty, iff_false, not_and]
  intro _ hcard
  let T := Finset.univ.filter fun r : Fin n ↦ 1 < prefCount α r
  have hmul : 2 * T.card ≤ ∑ r ∈ T, prefCount α r := by
    calc 2 * T.card = ∑ _r ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul]; omega
      _ ≤ ∑ r ∈ T, prefCount α r := Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2
  have hle_sum : ∑ r ∈ T, prefCount α r ≤ ∑ r : Fin n, prefCount α r :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum_n : ∑ r : Fin n, prefCount α r = n := sum_prefCount α
  dsimp [T] at hmul hle_sum
  omega

/-- Distinct tie counts give disjoint sets `rfrSet n k₁` and `rfrSet n k₂`. -/
theorem pairwiseDisjoint_rfrSet (n : ℕ) : (Set.univ : Set ℕ).PairwiseDisjoint (rfrSet n) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro α h1 h2
  exact hne ((mem_rfrSet.mp h1).2.symm.trans (mem_rfrSet.mp h2).2)

/-- Sharp partition of `fubiniRankings n` by tie count `k ∈ {0, …, ⌊n / 2⌋}`. -/
theorem biUnion_range_rfrSet (n : ℕ) :
    (Finset.range (n / 2 + 1)).biUnion (rfrSet n) = fubiniRankings n := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_rfrSet, mem_fubiniRankings]
  constructor
  · rintro ⟨k, _, hFub, _⟩
    exact hFub
  · intro hFub
    let k := ((orderedPartitionOfFubini α).filter fun B ↦ 1 < B.card).length
    have hk_le : k ≤ n / 2 := by
      by_contra hnot
      have hgt : n / 2 < k := lt_of_not_ge hnot
      have hmem : α ∈ rfrSet n k := mem_rfrSet.mpr ⟨hFub, rfl⟩
      rw [rfrSet_eq_empty_of_div_lt hgt] at hmem
      exact Finset.notMem_empty α hmem
    exact ⟨k, Nat.lt_succ_of_le hk_le, hFub, rfl⟩

/-- Equivalent partition of `fubiniRankings n` over `0 ≤ k ≤ n` (terms for `k > n / 2` vanish). -/
theorem biUnion_range_succ_rfrSet (n : ℕ) :
    (Finset.range (n + 1)).biUnion (rfrSet n) = fubiniRankings n := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_rfrSet]
  constructor
  · rintro ⟨k, _, hFub, _⟩
    exact mem_fubiniRankings.mpr hFub
  · intro hα
    rw [← biUnion_range_rfrSet n, Finset.mem_biUnion] at hα
    rcases hα with ⟨k, hk, hmem⟩
    have hkle : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨k, by omega, mem_rfrSet.mp hmem⟩

/-- Summing `|(rfrSet n k)|` over `0 ≤ k ≤ ⌊n / 2⌋` equals `Nat.orderedBell n`. -/
theorem sum_card_rfrSet (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), (rfrSet n k).card = Nat.orderedBell n := by
  rw [← card_fubiniRankings n, ← biUnion_range_rfrSet n, Finset.card_biUnion]
  intro k₁ _ k₂ _ hne
  exact pairwiseDisjoint_rfrSet n (Set.mem_univ k₁) (Set.mem_univ k₂) hne

/-- Section 5.4 witness at `n = 3`:
`|(rfrSet 3 0)| = 6`, `|(rfrSet 3 1)| = 7`, `|(rfrSet 3 2)| = 0`, `|(rfrSet 3 3)| = 0`. -/
theorem rfrSet_witness_fin3 :
    (rfrSet 3 0).card = 6 ∧ (rfrSet 3 1).card = 7 ∧
      (rfrSet 3 2).card = 0 ∧ (rfrSet 3 3).card = 0 := by
  have h0 : (rfrSet 3 0).card = 6 := by rw [card_rfrSet_zero]; decide
  have h2 : (rfrSet 3 2).card = 0 := by
    rw [rfrSet_eq_empty_of_div_lt (by decide), Finset.card_empty]
  have h3 : (rfrSet 3 3).card = 0 := by
    rw [rfrSet_eq_empty_of_div_lt (by decide), Finset.card_empty]
  have hsum := sum_card_rfrSet 3
  have hob : Nat.orderedBell 3 = 13 := by
    rw [← card_fubiniRankings 3]; exact fubiniRankings_witness_fin3.1
  rw [show 3 / 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, hob] at hsum
  exact ⟨h0, by omega, h2, h3⟩

end Papers.arxiv_2603_00693
