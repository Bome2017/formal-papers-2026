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

public import Papers.arxiv_2603_00693.UnitFubiniRecurrence
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Weakly Increasing Recurrence and Unit Fubini Outcome Enumeration

This module proves the general weakly increasing `ℓ`-interval recurrence used for Section 4
(`Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_recurrence`), decomposes
`ℓ`-interval outcome preimages into products over runs
(`Papers.arxiv_2603_00693.intervalOutcomeEquivMonotoneTuple`,
`Papers.arxiv_2603_00693.card_intervalOutcomePreimage_eq_prod`), and enumerates unit Fubini
rankings by parking outcome and run composition in terms of shifted Fibonacci numbers (`Section 3`).

## Main declarations

- `Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_recurrence`,
  `Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_of_le`: general recurrence and
  seed counts for weakly increasing `ℓ`-interval Fubini rankings.
- `Papers.arxiv_2603_00693.intervalOutcomePreimage`,
  `Papers.arxiv_2603_00693.unitOutcomePreimage`,
  `Papers.arxiv_2603_00693.card_intervalFubiniRankings_eq_sum_outcome`,
  `Papers.arxiv_2603_00693.intervalOutcomeEquivMonotoneTuple`,
  `Papers.arxiv_2603_00693.card_intervalOutcomePreimage_eq_prod`: outcome preimages and product
  decomposition over runs.
- `Papers.arxiv_2603_00693.card_monotone_unitFubiniRankings`,
  `Papers.arxiv_2603_00693.card_unitOutcomePreimage`,
  `Papers.arxiv_2603_00693.sum_perm_prod_blocksFun`,
  `Papers.arxiv_2603_00693.card_unitFubiniRankings_eq_sum_comp`,
  `Papers.arxiv_2603_00693.unit_fin3_comp_witness`: Section 3 Fibonacci enumeration by parking
  outcome and compositions (`Corollary 3.1`, `Theorem 3.1`, `Corollary 3.2`, `n = 3` witness).

## Source correspondence

- `Final.tex` (Section 3, `arXiv:2603.00693v1`, L985–L1072):
  - Corollary 3.1:
    `card_monotone_unitFubiniRankings`.
  - Theorem 3.1: `card_unitOutcomePreimage`.
  - Corollary 3.2:
    `card_unitFubiniRankings_eq_sum_comp`.
  - Section 3 Example (L1047–L1072): `unit_fin3_comp_witness`.

## Formalization Notes

None for the results in this module (`F₁ = 1, F₂ = 2` matches Section 3 L988; the conflicting
Introduction seed `F₁ = F₂ = 1` at L268 is documented in `ExamplesAndErrata.lean` and
`README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Weakly increasing `ℓ`-interval Fubini rankings and general recurrence -/

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun c : Fin n ↦ c.1 < k).card = k := by
  refine (Finset.card_bij
    (fun c hc ↦ (⟨c.1, (Finset.mem_filter.mp hc).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun t _ ↦ ⟨⟨t.1, lt_of_lt_of_le t.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)).trans
    (Finset.card_fin k)

private lemma monotone_intervalFubini_firstBlock_eq {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → Fin n} (hmono : Monotone α) :
    let zeroFin : Fin n := ⟨0, hn⟩
    let k : ℕ := prefCount α zeroFin
    ∀ c : Fin n, α c = zeroFin ↔ c.1 < k := by
  intro zeroFin k c
  have hle_c : ∀ {c₁ c₂ : Fin n}, c₁ ≤ c₂ → α c₂ = zeroFin → α c₁ = zeroFin := by
    intro c₁ c₂ hc' hcz
    apply le_antisymm _ (Fin.le_def.mpr (Nat.zero_le _))
    calc α c₁ ≤ α c₂ := hmono hc'
      _ = zeroFin := hcz
  have hset : (Finset.univ.filter fun c' : Fin n ↦ α c' = zeroFin) =
      Finset.univ.filter fun c' : Fin n ↦ c'.1 < k := by
    by_cases hall : ∀ c' : Fin n, α c' = zeroFin
    · have hk_n : k = n := by
        dsimp [k]
        rw [prefCount_def, Finset.filter_true_of_mem (fun c' _ ↦ hall c'), Finset.card_univ,
          Fintype.card_fin]
      ext c'
      simp [hall c', hk_n]
    · push Not at hall
      obtain ⟨c₁, hc₁⟩ := hall
      let S := Finset.univ.filter fun c' : Fin n ↦ α c' ≠ zeroFin
      have hS_ne : S.Nonempty := ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩⟩
      let m₀ := S.min' hS_ne
      have hm₀_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
      have hlt_eq : ∀ c' : Fin n, α c' = zeroFin ↔ c'.1 < m₀.1 := by
        intro c'
        constructor
        · intro hc'
          by_contra hnot
          have hm₀_le : m₀ ≤ c' := Fin.le_def.mpr (le_of_not_gt hnot)
          exact hm₀_mem.2 (hle_c hm₀_le hc')
        · intro hc'
          by_contra hne
          have hmem : c' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          exact not_lt_of_ge (Fin.le_def.mp (S.min'_le c' hmem)) hc'
      have hk_eq : k = m₀.1 := by
        dsimp [k]
        rw [prefCount_def]
        have hf : (Finset.univ.filter fun c' : Fin n ↦ α c' = zeroFin) =
            Finset.univ.filter fun c' : Fin n ↦ c'.1 < m₀.1 := by
          ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_eq]
        rw [hf]
        exact card_filter_lt_eq m₀.isLt.le
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_eq, hk_eq]
  have hc_mem := Finset.ext_iff.mp hset c
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hc_mem

private lemma insertFirstBlock_monotone {n k : ℕ} (hk : k ≤ n)
    (β : Fin (n - k) → Fin (n - k)) (hmono : Monotone β) :
    let B : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ c.1 < k
    have hB : B.card = k := card_filter_lt_eq hk
    let e : Fin (n - k) ≃ {y : Fin n // y ∉ B} :=
      { toFun := fun t ↦ ⟨⟨t.1 + k, by have ht := t.isLt; omega⟩, by simp [B]⟩
        invFun := fun y ↦ ⟨y.1.1 - k, by
          have hy := y.2; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
          omega⟩
        left_inv := fun t ↦ Fin.ext (by dsimp; omega)
        right_inv := fun y ↦ Subtype.ext (Fin.ext (by
          have hy := y.2; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
          dsimp; omega)) }
    Monotone (insertFirstBlock hk B hB e β) := by
  intro B hB e c₁ c₂ hc
  by_cases h1 : c₁ ∈ B <;> by_cases h2 : c₂ ∈ B
  · rw [Fin.le_def, insertFirstBlock_mem hk B hB e β h1,
      insertFirstBlock_mem hk B hB e β h2]
  · rw [Fin.le_def, insertFirstBlock_mem hk B hB e β h1]
    exact Nat.zero_le _
  · exfalso
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1 h2
    have : c₁.1 ≤ c₂.1 := hc
    omega
  · rw [Fin.le_def, insertFirstBlock_notMem hk B hB e β h1,
      insertFirstBlock_notMem hk B hB e β h2]
    have hc1 : k ≤ c₁.1 := by simpa [B] using h1
    have hc2 : k ≤ c₂.1 := by simpa [B] using h2
    have hle_t : (e.symm ⟨c₁, h1⟩) ≤ (e.symm ⟨c₂, h2⟩) := by
      change c₁.1 - k ≤ c₂.1 - k
      have : c₁.1 ≤ c₂.1 := hc
      omega
    exact Nat.add_le_add_right (Fin.le_def.mp (hmono hle_t)) k

private lemma card_monotone_filter_cast {a b : ℕ} (h : a = b) (ℓ : ℕ) :
    (Finset.univ.filter fun β : Fin a → Fin a ↦ IsIntervalFubiniRanking β ℓ ∧ Monotone β).card =
      (Finset.univ.filter fun β : Fin b → Fin b ↦
        IsIntervalFubiniRanking β ℓ ∧ Monotone β).card := by
  subst h; rfl

/-- Weakly increasing `ℓ`-interval Fubini rankings satisfy the `(min (ℓ + 1) n)`-term recurrence
for every `1 ≤ n`. -/
theorem card_monotone_intervalFubiniRankings_recurrence (n ℓ : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun α : Fin n → Fin n ↦
        IsIntervalFubiniRanking α ℓ ∧ Monotone α).card =
      ∑ x ∈ Finset.range (min (ℓ + 1) n),
        (Finset.univ.filter fun β : Fin (n - 1 - x) → Fin (n - 1 - x) ↦
          IsIntervalFubiniRanking β ℓ ∧ Monotone β).card := by
  let zeroFin : Fin n := ⟨0, hn⟩
  have hmaps :
      ∀ α ∈ (Finset.univ.filter fun α : Fin n → Fin n ↦
          IsIntervalFubiniRanking α ℓ ∧ Monotone α),
        prefCount α zeroFin - 1 ∈ Finset.range (min (ℓ + 1) n) := by
    intro α hα
    have ⟨hα_int, _⟩ := (Finset.mem_filter.mp hα).2
    have hpos : 0 < prefCount α zeroFin := hα_int.1.1 hn
    have hle1 : prefCount α zeroFin ≤ ℓ + 1 := hα_int.2 zeroFin
    have hle2 : prefCount α zeroFin ≤ n := by
      rw [prefCount_def]
      simpa [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun c : Fin n ↦ α c = zeroFin)
    rw [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_lt : x < min (ℓ + 1) n := Finset.mem_range.mp hx
  have hx_le_ell : x + 1 ≤ ℓ + 1 := lt_of_lt_of_le hx_lt (min_le_left _ _)
  have hx_le_n : x + 1 ≤ n := lt_of_lt_of_le hx_lt (min_le_right _ _)
  have hsub_eq : n - (x + 1) = n - 1 - x := by omega
  let B : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ c.1 < x + 1
  have hB : B.card = x + 1 := card_filter_lt_eq hx_le_n
  let e : Fin (n - (x + 1)) ≃ {y : Fin n // y ∉ B} :=
    { toFun := fun t ↦ ⟨⟨t.1 + (x + 1), by have ht := t.isLt; omega⟩, by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega⟩
      invFun := fun y ↦ ⟨y.1.1 - (x + 1), by
        have hy := y.2; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
        omega⟩
      left_inv := fun t ↦ Fin.ext (by dsimp; omega)
      right_inv := fun y ↦ Subtype.ext (Fin.ext (by
        have hy := y.2; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
        dsimp; omega)) }
  rw [← card_monotone_filter_cast hsub_eq ℓ]
  refine Finset.card_bij
    (fun α _ ↦ fun t : Fin (n - (x + 1)) ↦ ⟨(α (e t).1 : ℕ) - (x + 1), by
      have ht_lt := t.isLt
      have hlt := (α (e t).1).isLt
      omega⟩)
    (fun α hα ↦ by
      have ⟨hα_mem, hα_x⟩ := Finset.mem_filter.mp hα
      have ⟨hα_int, hα_mono⟩ := (Finset.mem_filter.mp hα_mem).2
      have hpos : 0 < prefCount α zeroFin := hα_int.1.1 hn
      have hk_eq : prefCount α zeroFin = x + 1 := by omega
      have hfirst := monotone_intervalFubini_firstBlock_eq hn hα_mono
      let β : Fin (n - (x + 1)) → Fin (n - (x + 1)) := fun t ↦ ⟨(α (e t).1 : ℕ) - (x + 1), by
        have ht_lt := t.isLt
        have hlt := (α (e t).1).isLt
        omega⟩
      have hα_eq : insertFirstBlock hx_le_n B hB e β = α := by
        ext c : 1
        rw [Fin.ext_iff]
        by_cases hc : c ∈ B
        · rw [insertFirstBlock_mem hx_le_n B hB e β hc]
          have hc0 : α c = zeroFin := (hfirst c).mpr (by rw [hk_eq]; simpa [B] using hc)
          exact (congrArg Fin.val hc0).symm
        · rw [insertFirstBlock_notMem hx_le_n B hB e β hc]
          have hc_ne : α c ≠ zeroFin := fun h ↦ by
            have hcB := (hfirst c).mp h
            rw [hk_eq] at hcB
            exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcB⟩)
          have hc_ge : x + 1 ≤ (α c : ℕ) :=
            hk_eq ▸ firstBlock_ge_of_ne_zero hn hα_int.1 hc_ne
          have hce : (e (e.symm ⟨c, hc⟩)).1 = c :=
            congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
          dsimp only [β]
          rw [hce]
          omega
      have hinst := (insertFirstBlock_spec hx_le_n (Nat.succ_pos x) B hB e β ℓ).mp
      rw [hα_eq] at hinst
      have hβ_int := (hinst hα_int).2
      have hβ_mono : Monotone β := by
        intro t₁ t₂ ht
        rw [Fin.le_def]
        dsimp only [β]
        have hle_e : (e t₁).1 ≤ (e t₂).1 := Fin.le_def.mpr (Nat.add_le_add_right ht _)
        exact Nat.sub_le_sub_right (Fin.le_def.mp (hα_mono hle_e)) _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ_int, hβ_mono⟩)
    (fun α₁ hα₁ α₂ hα₂ heq ↦ by
      have ⟨h1_mem, h1_x⟩ := Finset.mem_filter.mp hα₁
      have ⟨h2_mem, h2_x⟩ := Finset.mem_filter.mp hα₂
      have ⟨h1_int, h1_mono⟩ := (Finset.mem_filter.mp h1_mem).2
      have ⟨h2_int, h2_mono⟩ := (Finset.mem_filter.mp h2_mem).2
      have hk1 : prefCount α₁ zeroFin = x + 1 := by
        have hpos : 0 < prefCount α₁ zeroFin := h1_int.1.1 hn
        omega
      have hk2 : prefCount α₂ zeroFin = x + 1 := by
        have hpos : 0 < prefCount α₂ zeroFin := h2_int.1.1 hn
        omega
      have hf1 := monotone_intervalFubini_firstBlock_eq hn h1_mono
      have hf2 := monotone_intervalFubini_firstBlock_eq hn h2_mono
      ext c : 1
      rw [Fin.ext_iff]
      by_cases hc : c.1 < x + 1
      · have h10 : α₁ c = zeroFin := (hf1 c).mpr (by rw [hk1]; exact hc)
        have h20 : α₂ c = zeroFin := (hf2 c).mpr (by rw [hk2]; exact hc)
        rw [h10, h20]
      · have h1_n : α₁ c ≠ zeroFin := fun h ↦ hc (hk1 ▸ (hf1 c).mp h)
        have h2_n : α₂ c ≠ zeroFin := fun h ↦ hc (hk2 ▸ (hf2 c).mp h)
        have hc_nmem : c ∉ B := by simpa [B] using hc
        let t := e.symm ⟨c, hc_nmem⟩
        have ht_val : (e t).1 = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc_nmem⟩)
        have hval := congrArg Fin.val (congrFun heq t)
        dsimp only at hval
        rw [ht_val] at hval
        have hge1 : x + 1 ≤ (α₁ c : ℕ) := hk1 ▸ firstBlock_ge_of_ne_zero hn h1_int.1 h1_n
        have hge2 : x + 1 ≤ (α₂ c : ℕ) := hk2 ▸ firstBlock_ge_of_ne_zero hn h2_int.1 h2_n
        omega)
    (fun β hβ ↦ by
      have ⟨hβ_int, hβ_mono⟩ := (Finset.mem_filter.mp hβ).2
      let α := insertFirstBlock hx_le_n B hB e β
      have hα_int : IsIntervalFubiniRanking α ℓ :=
        (insertFirstBlock_spec hx_le_n (Nat.succ_pos x) B hB e β ℓ).mpr ⟨hx_le_ell, hβ_int⟩
      have hα_mono : Monotone α := insertFirstBlock_monotone hx_le_n β hβ_mono
      have hk_α : prefCount α zeroFin = x + 1 := by
        rw [prefCount_def]
        have hzero : (Finset.univ.filter fun c : Fin n ↦ α c = zeroFin) = B := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          by_cases hc : c ∈ B
          · exact ⟨fun _ ↦ hc, fun _ ↦ insertFirstBlock_mem hx_le_n B hB e β hc⟩
          · have hcval : (α c : ℕ) = (β (e.symm ⟨c, hc⟩) : ℕ) + (x + 1) :=
              insertFirstBlock_notMem hx_le_n B hB e β hc
            have hz : (zeroFin : ℕ) = 0 := rfl
            refine ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hc⟩
        rw [hzero, hB]
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_int, hα_mono⟩,
        by omega⟩, ?_⟩
      ext t : 1
      rw [Fin.ext_iff]
      dsimp only
      rw [insertFirstBlock_apply_e hx_le_n B hB e β t]
      omega)

/-- For `1 ≤ n ≤ ℓ + 1`, every monotone Fubini ranking is `ℓ`-interval, so the count of
weakly increasing `ℓ`-interval Fubini rankings equals `2 ^ (n - 1)`. -/
theorem card_monotone_intervalFubiniRankings_of_le {n ℓ : ℕ} (hn : 1 ≤ n) (hle : n ≤ ℓ + 1) :
    (Finset.univ.filter fun α : Fin n → Fin n ↦
        IsIntervalFubiniRanking α ℓ ∧ Monotone α).card =
      2 ^ (n - 1) := by
  have hfilt : (Finset.univ.filter fun α : Fin n → Fin n ↦
        IsIntervalFubiniRanking α ℓ ∧ Monotone α) =
      Finset.univ.filter fun α : Fin n → Fin n ↦ IsFubiniRanking α ∧ Monotone α := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isIntervalFubiniRanking_of_sub_one_le (by omega : n - 1 ≤ ℓ)]
  rw [hfilt]
  exact card_monotone_fubiniRankings hn

/-! ### Unit Fubini outcome enumeration (Corollary 3.1, Theorem 3.1, Corollary 3.2) -/

/-- The finset of `ℓ`-interval Fubini rankings with fixed parking outcome `π`. -/
noncomputable def intervalOutcomePreimage {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    Finset (Fin n → Fin n) :=
  (fubiniOutcomePreimage π).filter fun α ↦ IsIntervalFubiniRanking α ℓ

/-- Definitional unfolding of `intervalOutcomePreimage`. -/
theorem intervalOutcomePreimage_def {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    intervalOutcomePreimage π ℓ =
      (fubiniOutcomePreimage π).filter fun α ↦ IsIntervalFubiniRanking α ℓ :=
  rfl

/-- Membership characterization for `intervalOutcomePreimage`. -/
@[simp, grind =]
theorem mem_intervalOutcomePreimage {n ℓ : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n} :
    α ∈ intervalOutcomePreimage π ℓ ↔
      ∃ hα : IsIntervalFubiniRanking α ℓ,
        parkingOutcome α (isParkingFunction_of_isFubiniRanking hα.1) = π := by
  simp only [intervalOutcomePreimage_def, Finset.mem_filter, mem_fubiniOutcomePreimage]
  constructor
  · rintro ⟨⟨_, hpo⟩, hℓ⟩
    exact ⟨hℓ, hpo⟩
  · rintro ⟨hℓ, hpo⟩
    exact ⟨⟨hℓ.1, hpo⟩, hℓ⟩

/-- Inclusion of `intervalOutcomePreimage π ℓ` into `intervalFubiniRankings n ℓ`. -/
theorem intervalOutcomePreimage_subset {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    intervalOutcomePreimage π ℓ ⊆ intervalFubiniRankings n ℓ := by
  intro α hα
  exact mem_intervalFubiniRankings.mpr (mem_intervalOutcomePreimage.mp hα).1

/-- Partitioning `intervalFubiniRankings n ℓ` by parking outcome `π : Equiv.Perm (Fin n)`. -/
theorem card_intervalFubiniRankings_eq_sum_outcome (n ℓ : ℕ) :
    (intervalFubiniRankings n ℓ).card =
      ∑ π : Equiv.Perm (Fin n), (intervalOutcomePreimage π ℓ).card := by
  have heq : (intervalFubiniRankings n ℓ).card =
      (Finset.univ : Finset {α : Fin n → Fin n // IsIntervalFubiniRanking α ℓ}).card := by
    rw [intervalFubiniRankings_def, Finset.card_univ, Fintype.card_subtype]
  rw [heq, Finset.card_eq_sum_card_fiberwise
    (f := fun α : {α : Fin n → Fin n // IsIntervalFubiniRanking α ℓ} ↦
      parkingOutcome α.1 (isParkingFunction_of_isFubiniRanking α.2.1))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  refine Finset.card_bij (fun α _ ↦ α.1)
    (fun α hα ↦ mem_intervalOutcomePreimage.mpr ⟨α.2, (Finset.mem_filter.mp hα).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun α hα ↦ by
      obtain ⟨hα_int, hpo⟩ := mem_intervalOutcomePreimage.mp hα
      exact ⟨⟨α, hα_int⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpo⟩, rfl⟩)

/-- The finset of unit Fubini rankings with fixed parking outcome `π`. -/
noncomputable def unitOutcomePreimage {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n → Fin n) :=
  intervalOutcomePreimage π 1

/-- Definitional unfolding of `unitOutcomePreimage`. -/
theorem unitOutcomePreimage_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    unitOutcomePreimage π = intervalOutcomePreimage π 1 :=
  rfl

/-- Membership characterization for `unitOutcomePreimage`. -/
@[simp, grind =]
theorem mem_unitOutcomePreimage {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n} :
    α ∈ unitOutcomePreimage π ↔
      ∃ hα : IsUnitFubiniRanking α,
        parkingOutcome α (isParkingFunction_of_isFubiniRanking hα.1) = π :=
  mem_intervalOutcomePreimage

/-- Bijection between `intervalOutcomePreimage π ℓ` and independent tuples of per-run weakly
increasing `ℓ`-interval Fubini rankings. -/
noncomputable def intervalOutcomeEquivMonotoneTuple {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    {α : Fin n → Fin n // α ∈ intervalOutcomePreimage π ℓ} ≃
      ∀ r : Fin (runComposition π).length,
        {f : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
          IsIntervalFubiniRanking f ℓ ∧ Monotone f} where
  toFun α :=
    let α' : {x : Fin n → Fin n // x ∈ fubiniOutcomePreimage π} :=
      ⟨α.1, mem_fubiniOutcomePreimage.mpr
        ⟨(mem_intervalOutcomePreimage.mp α.2).1.1, (mem_intervalOutcomePreimage.mp α.2).2⟩⟩
    have hle := (forall_prefCount_fubiniOutcomeEquivMonotoneTuple_le_iff π α' (ℓ + 1)).mp
      (mem_intervalOutcomePreimage.mp α.2).1.2
    fun r ↦ ⟨(fubiniOutcomeEquivMonotoneTuple π α' r).1,
      ⟨(fubiniOutcomeEquivMonotoneTuple π α' r).2.1, hle r⟩,
      (fubiniOutcomeEquivMonotoneTuple π α' r).2.2⟩
  invFun f :=
    let f' : ∀ r : Fin (runComposition π).length,
        {g : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
          IsFubiniRanking g ∧ Monotone g} :=
      fun r ↦ ⟨(f r).1, (f r).2.1.1, (f r).2.2⟩
    let α' := (fubiniOutcomeEquivMonotoneTuple π).symm f'
    have hα_out : α'.1 ∈ fubiniOutcomePreimage π := α'.2
    have hα_fub := mem_fubiniOutcomePreimage.mp hα_out
    have hle : ∀ v : Fin n, prefCount α'.1 v ≤ ℓ + 1 := by
      have hsymm : α'.1 = glueRuns π (fun r ↦ (f r).1) :=
        fubiniOutcomeEquivMonotoneTuple_symm_apply π f'
      rw [hsymm]
      exact (prefCount_glueRuns_le_iff π (fun r ↦ (f r).1) (ℓ + 1)).mpr
        fun r w ↦ (f r).2.1.2 w
    ⟨α'.1, mem_intervalOutcomePreimage.mpr ⟨⟨hα_fub.1, hle⟩, hα_fub.2⟩⟩
  left_inv α := by
    apply Subtype.ext
    dsimp only
    let α' : {x : Fin n → Fin n // x ∈ fubiniOutcomePreimage π} :=
      ⟨α.1, mem_fubiniOutcomePreimage.mpr
        ⟨(mem_intervalOutcomePreimage.mp α.2).1.1, (mem_intervalOutcomePreimage.mp α.2).2⟩⟩
    exact congrArg Subtype.val ((fubiniOutcomeEquivMonotoneTuple π).symm_apply_apply α')
  right_inv f := by
    ext1 r
    apply Subtype.ext
    dsimp only
    let f' : ∀ r : Fin (runComposition π).length,
        {g : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
          IsFubiniRanking g ∧ Monotone g} :=
      fun r ↦ ⟨(f r).1, (f r).2.1.1, (f r).2.2⟩
    exact congrArg (fun g ↦ (g r).1) ((fubiniOutcomeEquivMonotoneTuple π).apply_symm_apply f')

/-- Product formula for the number of `ℓ`-interval Fubini rankings with fixed parking outcome
`π` in terms of monotone `ℓ`-interval counts along the runs of `π`. -/
theorem card_intervalOutcomePreimage_eq_prod {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    (intervalOutcomePreimage π ℓ).card =
      ∏ r : Fin (runComposition π).length,
        (Finset.univ.filter fun
            f : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) ↦
          IsIntervalFubiniRanking f ℓ ∧ Monotone f).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (intervalOutcomeEquivMonotoneTuple π ℓ),
    Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fintype.card_subtype]

/-- **Corollary 3.1** (`arXiv:2603.00693v1`, Section 3): for every `n : ℕ`, the number of
monotone unit Fubini rankings of length `n` (equivalently, unit Fubini rankings with identity
parking outcome `123⋯n`) equals the shifted Fibonacci number `Nat.fib (n + 1)`
(where `F_1 = 1, F_2 = 2`). -/
theorem card_monotone_unitFubiniRankings (n : ℕ) :
    (Finset.univ.filter fun α : Fin n → Fin n ↦
        IsUnitFubiniRanking α ∧ Monotone α).card = Nat.fib (n + 1) ∧
      (unitOutcomePreimage (1 : Equiv.Perm (Fin n))).card = Nat.fib (n + 1) := by
  have hmono :
      (Finset.univ.filter fun α : Fin n → Fin n ↦
          IsUnitFubiniRanking α ∧ Monotone α).card = Nat.fib (n + 1) := by
    have heq_f : ∀ m : ℕ,
        (Finset.univ.filter fun α : Fin m → Fin m ↦
            IsUnitFubiniRanking α ∧ Monotone α).card =
          (Finset.univ.filter fun α : Fin m → Fin m ↦
            IsIntervalFubiniRanking α 1 ∧ Monotone α).card :=
      fun _ ↦ rfl
    rw [heq_f n]
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | k
      · have h0 : (Finset.univ.filter fun α : Fin 0 → Fin 0 ↦
            IsIntervalFubiniRanking α 1 ∧ Monotone α).card = 1 := by decide
        rw [h0, Nat.fib_one]
      · rw [card_monotone_intervalFubiniRankings_of_le (by omega) (by omega), Nat.fib_two]
        decide
      · have hrec := card_monotone_intervalFubiniRankings_recurrence (k + 2) 1 (by omega)
        rw [min_eq_left (by omega : 1 + 1 ≤ k + 2), Finset.sum_range_succ,
          Finset.sum_range_one] at hrec
        have hsub0 : k + 2 - 1 - 0 = k + 1 := by omega
        have hsub1 : k + 2 - 1 - 1 = k := by omega
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        rw [hrec]
        have heq0 : (Finset.univ.filter fun β : Fin (k + 2 - 1 - 0) → Fin (k + 2 - 1 - 0) ↦
            IsIntervalFubiniRanking β 1 ∧ Monotone β).card = Nat.fib (k + 2) := by
          simpa [hsub0] using ih1
        have heq1 : (Finset.univ.filter fun β : Fin (k + 2 - 1 - 1) → Fin (k + 2 - 1 - 1) ↦
            IsIntervalFubiniRanking β 1 ∧ Monotone β).card = Nat.fib (k + 1) := by
          simpa [hsub1] using ih0
        have hfib : Nat.fib (k + 2) + Nat.fib (k + 1) = Nat.fib (k + 1 + 1 + 1) :=
          (add_comm _ _).trans (Nat.fib_add_two (n := k + 1)).symm
        rw [heq0, heq1, hfib]
  have hpre : (unitOutcomePreimage (1 : Equiv.Perm (Fin n))).card = Nat.fib (n + 1) := by
    rw [← hmono]
    refine Finset.card_bij (fun α _ ↦ α)
      (fun α hα ↦ by
        obtain ⟨hα_u, hpo⟩ := mem_unitOutcomePreimage.mp hα
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_u,
          (parkingOutcome_eq_one_iff_monotone hα_u.1).mp hpo⟩)
      (fun _ _ _ _ h ↦ h)
      (fun α hα ↦ by
        obtain ⟨hα_u, hα_m⟩ := (Finset.mem_filter.mp hα).2
        exact ⟨α, mem_unitOutcomePreimage.mpr
          ⟨hα_u, (parkingOutcome_eq_one_iff_monotone hα_u.1).mpr hα_m⟩, rfl⟩)
  exact ⟨hmono, hpre⟩

/-- **Theorem 3.1** (`arXiv:2603.00693v1`, Section 3): for every permutation
`π : Equiv.Perm (Fin n)`, the number of unit Fubini rankings with parking outcome `π` equals the
product of shifted Fibonacci numbers indexed by the run lengths of `π`:
`|(unitOutcomePreimage π)| = ∏ r, Nat.fib ((runComposition π).blocksFun r + 1)`. -/
theorem card_unitOutcomePreimage {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (unitOutcomePreimage π).card =
      ∏ r : Fin (runComposition π).length,
        Nat.fib ((runComposition π).blocksFun r + 1) := by
  rw [unitOutcomePreimage_def, card_intervalOutcomePreimage_eq_prod π 1]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact (card_monotone_unitFubiniRankings ((runComposition π).blocksFun r)).1

/-- Grouping any run-product function over `Equiv.Perm (Fin n)` by run composition `c` and its
number of parts `k ∈ [1, n]`. -/
theorem sum_perm_prod_blocksFun {n : ℕ} (hn : 1 ≤ n) (w : ℕ → ℕ) :
    (∑ π : Equiv.Perm (Fin n),
        ∏ r : Fin (runComposition π).length, w ((runComposition π).blocksFun r)) =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = k),
          compPermCount n c * ∏ r : Fin c.length, w (c.blocksFun r) := by
  have hprod_list : ∀ c : Composition n,
      ∏ r : Fin c.length, w (c.blocksFun r) = (c.blocks.map w).prod := by
    intro c
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [Composition.length]) fun i hi₁ hi₂ ↦ ?_
    simp [Composition.blocksFun]
  have hcongr_perm : ∀ π : Equiv.Perm (Fin n),
      ∏ r : Fin (runComposition π).length, w ((runComposition π).blocksFun r) =
        ((runComposition π).blocks.map w).prod :=
    fun π ↦ hprod_list (runComposition π)
  simp_rw [hcongr_perm]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) runComposition]
  have hstep1 :
      ∑ c : Composition n,
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ runComposition π = c),
            ((runComposition π).blocks.map w).prod =
        ∑ c : Composition n, compPermCount n c * (c.blocks.map w).prod := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ (c.blocks.map w).prod)
        (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
      Finset.sum_const, smul_eq_mul, compPermCount_def]
  rw [hstep1]
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Composition n)),
      c.length ∈ Finset.Icc 1 n := by
    intro c _
    rw [Finset.mem_Icc]
    exact ⟨c.length_pos_of_pos hn, c.length_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hprod_list c]

/-- **Corollary 3.2** (`arXiv:2603.00693v1`, Section 3): for every `1 ≤ n`, the number of unit
Fubini rankings of length `n` equals the composition-weighted sum of Fibonacci products:
`|(unitFubiniRankings n)| =
∑ k ∈ Finset.Icc 1 n, ∑ c ∈ univ.filter (fun c ↦ c.length = k),
  compPermCount n c * ∏ r, Nat.fib (c.blocksFun r + 1)`. -/
theorem card_unitFubiniRankings_eq_sum_comp {n : ℕ} (hn : 1 ≤ n) :
    (unitFubiniRankings n).card =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = k),
          compPermCount n c * ∏ r : Fin c.length, Nat.fib (c.blocksFun r + 1) := by
  rw [unitFubiniRankings_def, card_intervalFubiniRankings_eq_sum_outcome n 1]
  have hcongr : ∑ π : Equiv.Perm (Fin n), (intervalOutcomePreimage π 1).card =
      ∑ π : Equiv.Perm (Fin n), ∏ r : Fin (runComposition π).length,
        Nat.fib ((runComposition π).blocksFun r + 1) :=
    Finset.sum_congr rfl fun π _ ↦ card_unitOutcomePreimage π
  rw [hcongr]
  exact sum_perm_prod_blocksFun hn (fun m ↦ Nat.fib (m + 1))

/-- Section 3 worked example (`arXiv:2603.00693v1`, L1047–L1072): evaluating Corollary 3.2 at
`n = 3` yields `1 * 3 + (2 * 2 * 1 + 2 * 1 * 2) + 1 * 1 * 1 * 1 = 12 = (unitFubiniRankings 3).card`.
-/
theorem unit_fin3_comp_witness :
    let c3 : Composition 3 := ⟨[3], by decide, by decide⟩
    let c21 : Composition 3 := ⟨[2, 1], by decide, by decide⟩
    let c12 : Composition 3 := ⟨[1, 2], by decide, by decide⟩
    let c111 : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩
    compPermCount 3 c3 * Nat.fib (3 + 1) +
      (compPermCount 3 c21 * Nat.fib (2 + 1) * Nat.fib (1 + 1) +
        compPermCount 3 c12 * Nat.fib (1 + 1) * Nat.fib (2 + 1)) +
      compPermCount 3 c111 * Nat.fib (1 + 1) * Nat.fib (1 + 1) * Nat.fib (1 + 1) =
        (unitFubiniRankings 3).card ∧
      (unitFubiniRankings 3).card = 12 := by
  intro c3 c21 c12 c111
  obtain ⟨h3, h21, h12, h111⟩ := compPermCount_fin3_witness
  have hc3 : compPermCount 3 c3 = 1 := h3
  have hc21 : compPermCount 3 c21 = 2 := h21
  have hc12 : compPermCount 3 c12 = 2 := h12
  have hc111 : compPermCount 3 c111 = 1 := h111
  have hu3 : (unitFubiniRankings 3).card = 12 := unitFubiniRankings_witness_fin3.1
  rw [hc3, hc21, hc12, hc111, hu3]
  decide

end Papers.arxiv_2603_00693
