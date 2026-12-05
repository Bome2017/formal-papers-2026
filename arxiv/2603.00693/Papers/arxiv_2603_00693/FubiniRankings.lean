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

public import PaperLib.Combinatorics.ParkingFunction.Excess
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Data.Fintype.Perm

/-!
# Fubini Rankings and Equivalent Characterizations

This module develops Fubini rankings `Papers.arxiv_2603_00693.IsFubiniRanking` on
`Fin n → Fin n` (0-indexed encoding of `[n]ⁿ` where entry `α i` represents rank `(α i : ℕ) + 1`),
their cumulative-count and sorting characterizations, inclusion into
`Combinatorics.IsParkingFunction`, and permutation containment.

## Main declarations

- `Papers.arxiv_2603_00693.IsFubiniRanking`, `Papers.arxiv_2603_00693.fubiniRankings`:
  predicate, decidability, permutation invariance, and finset of Fubini rankings of length `n`.
- `Papers.arxiv_2603_00693.isFubiniRanking_iff_eq_card_lt`,
  `Papers.arxiv_2603_00693.isFubiniRanking_iff_sort_eq`: equivalent characterizations of Fubini
  rankings via strict-lower-rank counts and weakly increasing rearrangements (`Lemma 2.1`).
- `Papers.arxiv_2603_00693.isParkingFunction_of_isFubiniRanking`,
  `Papers.arxiv_2603_00693.isFubiniRanking_of_perm`: inclusion of Fubini rankings into parking
  functions and permutations into Fubini rankings.

## Source correspondence

- `Final.tex` (`arXiv:2603.00693v1`):
  - Definition 2.1: `IsFubiniRanking`.
  - Lemma 2.1:
    `isFubiniRanking_iff_sort_eq`.
  - Section 1 (`L242`): `isParkingFunction_of_isFubiniRanking`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics

/-! ### Definition and basic API for Fubini rankings -/

/-- A preference tuple `α : Fin n → Fin n` (0-indexed: `α i` encodes rank `(α i : ℕ) + 1`) is a
*Fubini ranking* with `n` competitors if:
1. when `0 < n`, at least one competitor achieves rank `0` (`0 < prefCount α 0`);
2. whenever `k = prefCount α j > 0` competitors tie at rank `j`, the `k - 1` subsequent ranks
   `j + 1, …, j + k - 1` do not appear; and
3. if some competitor has rank strictly greater than `j`, then the next available rank `j + k`
   lies below `n` and is achieved by at least one competitor. -/
def IsFubiniRanking {n : ℕ} (α : Fin n → Fin n) : Prop :=
  (∀ h : 0 < n, 0 < prefCount α ⟨0, h⟩) ∧
    ∀ j : Fin n, 0 < prefCount α j →
      (∀ k : Fin n, j < k → (k : ℕ) < (j : ℕ) + prefCount α j → prefCount α k = 0) ∧
      ((∃ i : Fin n, j < α i) →
        ∃ h : (j : ℕ) + prefCount α j < n,
          0 < prefCount α ⟨(j : ℕ) + prefCount α j, h⟩)

/-- Definitional unfolding of `IsFubiniRanking`. -/
theorem isFubiniRanking_def {n : ℕ} (α : Fin n → Fin n) :
    IsFubiniRanking α =
      ((∀ h : 0 < n, 0 < prefCount α ⟨0, h⟩) ∧
        ∀ j : Fin n, 0 < prefCount α j →
          (∀ k : Fin n, j < k → (k : ℕ) < (j : ℕ) + prefCount α j → prefCount α k = 0) ∧
          ((∃ i : Fin n, j < α i) →
            ∃ h : (j : ℕ) + prefCount α j < n,
              0 < prefCount α ⟨(j : ℕ) + prefCount α j, h⟩)) :=
  rfl

/-- Logical equivalence unfolding `IsFubiniRanking`. -/
theorem isFubiniRanking_iff {n : ℕ} {α : Fin n → Fin n} :
    IsFubiniRanking α ↔
      (∀ h : 0 < n, 0 < prefCount α ⟨0, h⟩) ∧
        ∀ j : Fin n, 0 < prefCount α j →
          (∀ k : Fin n, j < k → (k : ℕ) < (j : ℕ) + prefCount α j → prefCount α k = 0) ∧
          ((∃ i : Fin n, j < α i) →
            ∃ h : (j : ℕ) + prefCount α j < n,
              0 < prefCount α ⟨(j : ℕ) + prefCount α j, h⟩) :=
  Iff.rfl

/-- Decidability instance for `IsFubiniRanking`. -/
instance instDecidableIsFubiniRanking {n : ℕ} (α : Fin n → Fin n) :
    Decidable (IsFubiniRanking α) :=
  decidable_of_iff' _ isFubiniRanking_iff

/-- Fubini rankings are invariant under permuting the competitors. -/
@[simp, grind =]
theorem isFubiniRanking_comp_equiv {n : ℕ} (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    IsFubiniRanking (α ∘ σ) ↔ IsFubiniRanking α := by
  have hpref : ∀ j : Fin n, prefCount (α ∘ σ) j = prefCount α j :=
    prefCount_comp_perm α σ
  simp only [isFubiniRanking_iff, hpref]
  constructor
  · rintro ⟨h0, hmain⟩
    refine ⟨h0, fun j hj ↦ ⟨(hmain j hj).1, fun hex ↦ (hmain j hj).2 ?_⟩⟩
    rcases hex with ⟨i, hi⟩
    exact ⟨σ.symm i, by simpa using hi⟩
  · rintro ⟨h0, hmain⟩
    refine ⟨h0, fun j hj ↦ ⟨(hmain j hj).1, fun hex ↦ (hmain j hj).2 ?_⟩⟩
    rcases hex with ⟨i, hi⟩
    exact ⟨σ i, hi⟩

/-- The finset of all Fubini rankings of length `n`. -/
def fubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsFubiniRanking

/-- Definitional unfolding of `fubiniRankings`. -/
theorem fubiniRankings_def (n : ℕ) :
    fubiniRankings n = Finset.univ.filter IsFubiniRanking :=
  rfl

/-- Membership characterization for `fubiniRankings`. -/
@[simp, grind =]
theorem mem_fubiniRankings {n : ℕ} {α : Fin n → Fin n} :
    α ∈ fubiniRankings n ↔ IsFubiniRanking α := by
  simp [fubiniRankings_def]

/-! ### Rank-count and sorting characterizations (Lemma 2.1) -/

private theorem isFubiniRanking_val_eq_card_lt_of_pos {n : ℕ} {α : Fin n → Fin n}
    (hα : IsFubiniRanking α) :
    ∀ m : ℕ, (hm : m < n) → 0 < prefCount α ⟨m, hm⟩ →
      m = (Finset.univ.filter fun c : Fin n ↦ α c < ⟨m, hm⟩).card := by
  intro m
  refine Nat.strong_induction_on m fun m ih hm hpos ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : (Finset.univ.filter fun c : Fin n ↦ α c < ⟨0, hm⟩) = ∅ := by
      ext c
      simp [Fin.lt_def]
    rw [hemp, Finset.card_empty]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let prev : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ j.1 < m ∧ 0 < prefCount α j
    have hprev_ne : prev.Nonempty :=
      ⟨⟨0, hm_pos.trans hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_pos, hα.1 _⟩⟩
    set j₀ : Fin n := prev.max' hprev_ne
    have hj₀_mem := Finset.mem_filter.mp (Finset.max'_mem prev hprev_ne)
    have hj₀_lt : j₀.1 < m := hj₀_mem.2.1
    have hj₀_pos : 0 < prefCount α j₀ := hj₀_mem.2.2
    have hex_gt : ∃ i : Fin n, j₀ < α i := by
      have hne : (Finset.univ.filter fun i : Fin n ↦ α i = ⟨m, hm⟩).Nonempty :=
        Finset.card_pos.mp (by simpa [prefCount_def] using hpos)
      rcases hne with ⟨i, hi⟩
      refine ⟨i, Fin.lt_def.mpr ?_⟩
      rw [(Finset.mem_filter.mp hi).2]
      exact hj₀_lt
    obtain ⟨hdis, hnext⟩ := hα.2 j₀ hj₀_pos
    obtain ⟨hj₁_lt, hj₁_pos⟩ := hnext hex_gt
    set m₁ : ℕ := j₀.1 + prefCount α j₀
    have hm₁_ge : m ≤ m₁ := by
      by_contra hlt
      have hm₁_lt_m : m₁ < m := lt_of_not_ge hlt
      have hmem : (⟨m₁, hj₁_lt⟩ : Fin n) ∈ prev :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁_lt_m, hj₁_pos⟩
      have hle_max := Finset.le_max' prev ⟨m₁, hj₁_lt⟩ hmem
      have hj₀_lt_m₁ : j₀.1 < m₁ := by omega
      exact not_le_of_gt hj₀_lt_m₁ (Fin.le_def.mp hle_max)
    have hm₁_le : m₁ ≤ m := by
      by_contra hlt
      have hm_lt_m₁ : m < m₁ := lt_of_not_ge hlt
      have hzero := hdis ⟨m, hm⟩ (Fin.lt_def.mpr hj₀_lt) hm_lt_m₁
      omega
    have hm_eq : m = j₀.1 + prefCount α j₀ := le_antisymm hm₁_ge hm₁_le
    have hj₀_eq : j₀.1 = (Finset.univ.filter fun c : Fin n ↦ α c < j₀).card := by
      have h := ih j₀.1 hj₀_lt j₀.isLt hj₀_pos
      have hfin : (⟨j₀.1, j₀.isLt⟩ : Fin n) = j₀ := Fin.ext rfl
      simpa [hfin] using h
    have hsplit :
        (Finset.univ.filter fun c : Fin n ↦ α c < ⟨m, hm⟩) =
          (Finset.univ.filter fun c : Fin n ↦ α c < j₀) ∪
            (Finset.univ.filter fun c : Fin n ↦ α c = j₀) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hcm
        have hlt_m : (α c).1 < m := Fin.lt_def.mp hcm
        rcases lt_or_ge (α c) j₀ with h1 | h2
        · exact Or.inl h1
        · rcases eq_or_lt_of_le h2 with heq | hgt
          · exact Or.inr heq.symm
          · exfalso
            have hpc_pos : 0 < prefCount α (α c) := by
              rw [prefCount_def]
              exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            have hlt_m₁ : (α c).1 < j₀.1 + prefCount α j₀ := hm_eq ▸ hlt_m
            have hzero := hdis (α c) hgt hlt_m₁
            omega
      · rintro (h1 | h2)
        · exact h1.trans (Fin.lt_def.mpr hj₀_lt)
        · rw [h2]
          exact Fin.lt_def.mpr hj₀_lt
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin n ↦ α c < j₀)
        (Finset.univ.filter fun c : Fin n ↦ α c = j₀) := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [Finset.mem_filter] at hc₁ hc₂
      exact lt_irrefl j₀ (hc₂.2 ▸ hc₁.2)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ← prefCount_def]
    omega

/-- Rank characterization of Fubini rankings: `α : Fin n → Fin n` is a Fubini ranking if and
only if every competitor's 0-indexed rank equals the number of competitors with strictly smaller
rank. -/
theorem isFubiniRanking_iff_eq_card_lt {n : ℕ} (α : Fin n → Fin n) :
    IsFubiniRanking α ↔
      ∀ i : Fin n, (α i : ℕ) = (Finset.univ.filter fun c : Fin n ↦ α c < α i).card := by
  constructor
  · intro hα i
    have hpos : 0 < prefCount α (α i) := by
      rw [prefCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have h := isFubiniRanking_val_eq_card_lt_of_pos hα (α i).1 (α i).isLt hpos
    have hfin : (⟨(α i).1, (α i).isLt⟩ : Fin n) = α i := Fin.ext rfl
    simpa [hfin] using h
  · intro hcard
    refine ⟨?_, ?_⟩
    · intro hn
      obtain ⟨i₀, _, hi₀_min⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin n)) α ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hemp : (Finset.univ.filter fun c : Fin n ↦ α c < α i₀) = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact hi₀_min c (Finset.mem_univ c)
      have hzero : (α i₀ : ℕ) = 0 := by rw [hcard i₀, hemp, Finset.card_empty]
      have hα0 : α i₀ = ⟨0, hn⟩ := Fin.ext hzero
      rw [prefCount_def]
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0⟩⟩
    · intro j hj
      obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp (by simpa [prefCount_def] using hj)
      have hi : α i = j := (Finset.mem_filter.mp hi_mem).2
      have hj_card : (j : ℕ) = (Finset.univ.filter fun c : Fin n ↦ α c < j).card := by
        simpa [hi] using hcard i
      have hle_sum :
          (Finset.univ.filter fun c : Fin n ↦ α c < j).card + prefCount α j =
            (Finset.univ.filter fun c : Fin n ↦ α c ≤ j).card := by
        have hsplit : (Finset.univ.filter fun c : Fin n ↦ α c ≤ j) =
            (Finset.univ.filter fun c : Fin n ↦ α c < j) ∪
              (Finset.univ.filter fun c : Fin n ↦ α c = j) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            le_iff_lt_or_eq]
        have hdisj : Disjoint (Finset.univ.filter fun c : Fin n ↦ α c < j)
            (Finset.univ.filter fun c : Fin n ↦ α c = j) := by
          rw [Finset.disjoint_left]
          intro c hc₁ hc₂
          rw [Finset.mem_filter] at hc₁ hc₂
          exact lt_irrefl j (hc₂.2 ▸ hc₁.2)
        rw [hsplit, Finset.card_union_of_disjoint hdisj, ← prefCount_def]
      refine ⟨?_, ?_⟩
      · intro k hjk hk_lt
        by_contra hne
        have hk_pos : 0 < prefCount α k := Nat.pos_of_ne_zero hne
        obtain ⟨c₀, hc₀_mem⟩ := Finset.card_pos.mp (by simpa [prefCount_def] using hk_pos)
        have hc₀ : α c₀ = k := (Finset.mem_filter.mp hc₀_mem).2
        have hk_card : (k : ℕ) = (Finset.univ.filter fun c : Fin n ↦ α c < k).card := by
          simpa [hc₀] using hcard c₀
        have hsub : (Finset.univ.filter fun c : Fin n ↦ α c ≤ j) ⊆
            Finset.univ.filter fun c : Fin n ↦ α c < k := by
          intro c hc
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ c, lt_of_le_of_lt (Finset.mem_filter.mp hc).2 hjk⟩
        have hle := Finset.card_le_card hsub
        omega
      · rintro ⟨i₁, hi₁⟩
        let above := Finset.univ.filter fun c : Fin n ↦ j < α c
        have habove_ne : above.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
        obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := Finset.exists_min_image above α habove_ne
        have hc₀_gt : j < α c₀ := (Finset.mem_filter.mp hc₀_mem).2
        have heq_set : (Finset.univ.filter fun c : Fin n ↦ α c < α c₀) =
            Finset.univ.filter fun c : Fin n ↦ α c ≤ j := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hc_lt
            by_contra hgt
            have hc_gt : j < α c := lt_of_not_ge hgt
            have hc_mem : c ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_gt⟩
            exact not_le_of_gt hc_lt (hc₀_min c hc_mem)
          · intro hc_le
            exact lt_of_le_of_lt hc_le hc₀_gt
        have hval_c₀ : (α c₀ : ℕ) = (j : ℕ) + prefCount α j := by
          rw [hcard c₀, heq_set, ← hle_sum, ← hj_card]
        have hlt_n : (j : ℕ) + prefCount α j < n := hval_c₀ ▸ (α c₀).isLt
        have hfin_eq : α c₀ = ⟨(j : ℕ) + prefCount α j, hlt_n⟩ := Fin.ext hval_c₀
        refine ⟨hlt_n, ?_⟩
        rw [prefCount_def]
        exact Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin_eq⟩⟩

/-- Every Fubini ranking is a classical parking function (`Combinatorics.IsParkingFunction`). -/
theorem isParkingFunction_of_isFubiniRanking {n : ℕ} {α : Fin n → Fin n}
    (hα : IsFubiniRanking α) : IsParkingFunction α := by
  rw [isFubiniRanking_iff_eq_card_lt] at hα
  rw [isParkingFunction_iff_comp_sort_le]
  intro i
  set β : Fin n → Fin n := α ∘ Tuple.sort α
  have hmono : Monotone β := Tuple.monotone_sort α
  have hcard : (β i : ℕ) = (Finset.univ.filter fun c : Fin n ↦ β c < β i).card := by
    have hi := hα (Tuple.sort α i)
    have hbij : (Finset.univ.filter fun c : Fin n ↦ β c < β i).card =
        (Finset.univ.filter fun c : Fin n ↦ α c < α (Tuple.sort α i)).card := by
      refine Finset.card_bij (fun c _ ↦ Tuple.sort α c)
        (fun c hc ↦ by simpa [β] using hc)
        (fun _ _ _ _ h ↦ (Tuple.sort α).injective h)
        (fun c hc ↦ ⟨(Tuple.sort α).symm c, by simpa [β] using hc, by simp⟩)
    rw [hbij]
    exact hi
  have hsub : (Finset.univ.filter fun c : Fin n ↦ β c < β i) ⊆
      Finset.univ.filter fun c : Fin n ↦ c < i := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    by_contra hle
    exact not_lt_of_ge (hmono (le_of_not_gt hle)) hc
  have hle_lt : (Finset.univ.filter fun c : Fin n ↦ c < i).card = i.1 := by
    rw [← Finset.card_range i.1]
    refine Finset.card_bij (fun c _ ↦ c.1)
      (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  exact Fin.le_def.mpr (hcard.symm ▸ (Finset.card_le_card hsub).trans_eq hle_lt)

/-- **Characterization of Fubini rankings (Lemma 2.1)**: `α : Fin n → Fin n` is a Fubini
ranking if and only if every entry of its weakly increasing rearrangement `β := α ∘ Tuple.sort α`
satisfies `β i = i` or `∃ h : 0 < i.1, β i = β ⟨i.1 - 1, _⟩`. -/
theorem isFubiniRanking_iff_sort_eq {n : ℕ} (α : Fin n → Fin n) :
    IsFubiniRanking α ↔
      let β := α ∘ Tuple.sort α
      ∀ i : Fin n, β i = i ∨
        ∃ _ : 0 < i.1, β i = β ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  dsimp only
  set β : Fin n → Fin n := α ∘ Tuple.sort α
  have hmono : Monotone β := Tuple.monotone_sort α
  have hsort_fub : IsFubiniRanking β ↔ IsFubiniRanking α :=
    isFubiniRanking_comp_equiv α (Tuple.sort α)
  rw [← hsort_fub, isFubiniRanking_iff_eq_card_lt]
  have hcard_lt_fin : ∀ i : Fin n,
      (Finset.univ.filter fun c : Fin n ↦ c < i).card = i.1 := by
    intro i
    rw [← Finset.card_range i.1]
    refine Finset.card_bij (fun c _ ↦ c.1)
      (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  have hlt_eq : ∀ i : Fin n, (∀ j : Fin n, j < i → β j < β i) →
      (Finset.univ.filter fun c : Fin n ↦ β c < β i).card = i.1 := by
    intro i hstrict
    have hset : (Finset.univ.filter fun c : Fin n ↦ β c < β i) =
        Finset.univ.filter fun c : Fin n ↦ c < i := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt
        by_contra hge
        exact not_lt_of_ge (hmono (le_of_not_gt hge)) hlt
      · intro hc
        exact hstrict c hc
    rw [hset, hcard_lt_fin]
  constructor
  · intro hcard i
    by_cases hi0 : i.1 = 0
    · left
      have hemp : (Finset.univ.filter fun c : Fin n ↦ β c < β i) = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact hmono (Fin.le_def.mpr (by omega))
      exact Fin.ext (by rw [hcard i, hemp, Finset.card_empty, hi0])
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      let prev : Fin n := ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      have hle : β prev ≤ β i := hmono (Fin.le_def.mpr (Nat.sub_le i.1 1))
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        have hstrict : ∀ j : Fin n, j < i → β j < β i := by
          intro j hj
          have hj_le : j ≤ prev := Fin.le_def.mpr (by
            have : j.1 < i.1 := hj
            change j.1 ≤ i.1 - 1
            omega)
          exact lt_of_le_of_lt (hmono hj_le) hlt
        exact Fin.ext (by rw [hcard i, hlt_eq i hstrict])
      · right
        exact ⟨hi_pos, heq.symm⟩
  · intro hstep
    suffices hind : ∀ m : ℕ, (hm : m < n) →
        (β ⟨m, hm⟩ : ℕ) = (Finset.univ.filter fun c : Fin n ↦ β c < β ⟨m, hm⟩).card by
      intro i
      simpa using hind i.1 i.isLt
    intro m
    induction m with
    | zero =>
      intro hm
      rcases hstep ⟨0, hm⟩ with h0 | ⟨hpos, _⟩
      · have hemp : (Finset.univ.filter fun c : Fin n ↦ β c < β ⟨0, hm⟩) = ∅ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_lt]
          exact hmono (Fin.le_def.mpr (Nat.zero_le c.1))
        rw [hemp, Finset.card_empty, h0]
      · dsimp at hpos
        omega
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      rcases hstep ⟨m + 1, hm⟩ with hdiag | ⟨_, heq⟩
      · have hprev_lt : β ⟨m, hm'⟩ < β ⟨m + 1, hm⟩ := by
          by_contra hnot
          have heq_m : β ⟨m, hm'⟩ = β ⟨m + 1, hm⟩ :=
            le_antisymm (hmono (Fin.le_def.mpr (Nat.le_succ m))) (le_of_not_gt hnot)
          have hm_card := ih hm'
          have hsub : (Finset.univ.filter fun c : Fin n ↦ β c < β ⟨m, hm'⟩) ⊆
              Finset.univ.filter fun c : Fin n ↦ c < ⟨m, hm'⟩ := by
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            by_contra hc_ge
            exact not_lt_of_ge (hmono (le_of_not_gt hc_ge)) hc
          have hle_m : (β ⟨m, hm'⟩ : ℕ) ≤ m := by
            rw [hm_card]
            exact (Finset.card_le_card hsub).trans_eq (hcard_lt_fin ⟨m, hm'⟩)
          have hval : (β ⟨m + 1, hm⟩ : ℕ) = m + 1 := congrArg Fin.val hdiag
          rw [← heq_m] at hval
          omega
        have hstrict : ∀ j : Fin n, j < ⟨m + 1, hm⟩ → β j < β ⟨m + 1, hm⟩ := by
          intro j hj
          have hj_le : j ≤ ⟨m, hm'⟩ := Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)
          exact lt_of_le_of_lt (hmono hj_le) hprev_lt
        rw [hlt_eq ⟨m + 1, hm⟩ hstrict]
        exact congrArg Fin.val hdiag
      · have heq' : β ⟨m + 1, hm⟩ = β ⟨m, hm'⟩ := by simpa using heq
        rw [heq']
        exact ih hm'

/-- Every permutation `π : Equiv.Perm (Fin n)` is a Fubini ranking. -/
theorem isFubiniRanking_of_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsFubiniRanking (π : Fin n → Fin n) := by
  rw [isFubiniRanking_iff_sort_eq]
  dsimp only
  intro i
  left
  have hcomp : ((π : Fin n → Fin n) ∘ Tuple.sort (π : Fin n → Fin n)) = id := by
    rw [Tuple.sort_perm]
    ext x
    simp
  exact congrFun hcomp i

end Papers.arxiv_2603_00693
