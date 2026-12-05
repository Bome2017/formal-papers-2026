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

public import Papers.arxiv_2603_00693.IntervalFubiniDefs
public import Mathlib.Analysis.Real.Sqrt

/-!
# First-Block Recurrence, OEIS A080599, and `√3` Closed Formula

This module establishes the first-block insertion construction
`Papers.arxiv_2603_00693.insertFirstBlock` for `ℓ`-interval Fubini rankings and uses it to
prove the binomial-sum recurrence `Papers.arxiv_2603_00693.card_intervalFubiniRankings_recurrence`
for `|FR_n(ℓ)|`, the OEIS A080599 recurrence
`Papers.arxiv_2603_00693.card_unitFubiniRankings_recurrence` for `|UFR_n|`, and the exact `√3`
closed formula `Papers.arxiv_2603_00693.card_unitFubiniRankings_closed_form` (`Section 3`).

## Main declarations

- `Papers.arxiv_2603_00693.insertFirstBlock`,
  `Papers.arxiv_2603_00693.firstBlock_ge_of_ne_zero`,
  `Papers.arxiv_2603_00693.insertFirstBlock_spec`: inserting a rank-`0` tie block `B` of size
  `k` and shifting remaining values by `k` preserves `IsIntervalFubiniRanking _ ℓ` iff `k ≤ ℓ + 1`.
- `Papers.arxiv_2603_00693.card_intervalFubiniRankings_recurrence`: binomial-sum recurrence for
  `|(intervalFubiniRankings n ℓ)|`.
- `Papers.arxiv_2603_00693.card_unitFubiniRankings_recurrence`,
  `Papers.arxiv_2603_00693.card_unitFubiniRankings_recurrence_real`,
  `Papers.arxiv_2603_00693.card_unitFubiniRankings_closed_form`: OEIS A080599 recurrence and
  `√3` closed-form formula in `ℝ` (`Section 3`, L981–L983).

## Source correspondence

- `Final.tex` (Section 3, `arXiv:2603.00693v1`, L980–L983):
  - `card_unitFubiniRankings_recurrence`, `card_unitFubiniRankings_recurrence_real`,
    `card_unitFubiniRankings_closed_form`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### First-block decomposition, A080599 recurrence, and `√3` closed formula -/

/-- Prepends a block `B` of size `k ≤ n` at rank `0` and shifts a Fubini ranking `β` on the
remaining `n - k` coordinates up by `k`. -/
def insertFirstBlock {n k : ℕ} (hk : k ≤ n) (B : Finset (Fin n)) (hB : B.card = k)
    (e : Fin (n - k) ≃ {y : Fin n // y ∉ B}) (β : Fin (n - k) → Fin (n - k)) :
    Fin n → Fin n :=
  fun y ↦
    if hy : y ∈ B then ⟨0, by
      have hpos : 0 < B.card := hB ▸ Nat.pos_of_ne_zero (fun hk0 ↦ by
        subst hk0; exact Finset.notMem_empty y (Finset.card_eq_zero.mp hB ▸ hy))
      exact lt_of_lt_of_le (hB ▸ hpos) hk⟩
    else ⟨(β (e.symm ⟨y, hy⟩) : ℕ) + k, by
      have hlt := (β (e.symm ⟨y, hy⟩)).isLt
      omega⟩

/-- Coordinates inside `B` receive rank `0` under `insertFirstBlock`. -/
theorem insertFirstBlock_mem {n k : ℕ} (hk : k ≤ n)
    (B : Finset (Fin n)) (hB : B.card = k)
    (e : Fin (n - k) ≃ {y : Fin n // y ∉ B}) (β : Fin (n - k) → Fin (n - k))
    {y : Fin n} (hy : y ∈ B) :
    (insertFirstBlock hk B hB e β y : ℕ) = 0 := by
  simp [insertFirstBlock, hy]

/-- Coordinates outside `B` receive their `β`-rank shifted by `k` under `insertFirstBlock`. -/
theorem insertFirstBlock_notMem {n k : ℕ} (hk : k ≤ n)
    (B : Finset (Fin n)) (hB : B.card = k)
    (e : Fin (n - k) ≃ {y : Fin n // y ∉ B}) (β : Fin (n - k) → Fin (n - k))
    {y : Fin n} (hy : y ∉ B) :
    (insertFirstBlock hk B hB e β y : ℕ) = (β (e.symm ⟨y, hy⟩) : ℕ) + k := by
  simp [insertFirstBlock, hy]

/-- Evaluates `insertFirstBlock` along the complement equivalence `e`. -/
theorem insertFirstBlock_apply_e {n k : ℕ} (hk : k ≤ n)
    (B : Finset (Fin n)) (hB : B.card = k)
    (e : Fin (n - k) ≃ {y : Fin n // y ∉ B}) (β : Fin (n - k) → Fin (n - k))
    (t : Fin (n - k)) :
    (insertFirstBlock hk B hB e β (e t).1 : ℕ) = (β t : ℕ) + k := by
  rw [insertFirstBlock_notMem hk B hB e β (e t).2, Subtype.coe_eta, e.symm_apply_apply]

/-- Every nonzero rank in a Fubini ranking `α` is at least the multiplicity `prefCount α 0` of
rank `0`. -/
theorem firstBlock_ge_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {α : Fin n → Fin n}
    (hα : IsFubiniRanking α) {c : Fin n} (hc : α c ≠ ⟨0, hn⟩) :
    prefCount α ⟨0, hn⟩ ≤ (α c : ℕ) := by
  have hchar := (isFubiniRanking_iff_eq_card_lt α).mp hα c
  have hc_pos : 0 < (α c : ℕ) := by
    have : (α c : ℕ) ≠ 0 := fun h0 ↦ hc (Fin.ext h0)
    omega
  have hsub : (Finset.univ.filter fun c' : Fin n ↦ α c' = ⟨0, hn⟩) ⊆
      Finset.univ.filter fun c' : Fin n ↦ α c' < α c := by
    intro c' hc'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ?_⟩
    have h0 : (α c' : ℕ) = 0 := congrArg Fin.val (Finset.mem_filter.mp hc').2
    omega
  rw [hchar, prefCount_def]
  exact Finset.card_le_card hsub

/-- Characterization of when `insertFirstBlock hk B hB e β` is an `ℓ`-interval Fubini ranking. -/
theorem insertFirstBlock_spec {n k : ℕ} (hk : k ≤ n) (hk_pos : 0 < k)
    (B : Finset (Fin n)) (hB : B.card = k)
    (e : Fin (n - k) ≃ {y : Fin n // y ∉ B}) (β : Fin (n - k) → Fin (n - k)) (ℓ : ℕ) :
    IsIntervalFubiniRanking (insertFirstBlock hk B hB e β) ℓ ↔
      k ≤ ℓ + 1 ∧ IsIntervalFubiniRanking β ℓ := by
  let α := insertFirstBlock hk B hB e β
  have hn : 0 < n := lt_of_lt_of_le hk_pos hk
  have hzero : (Finset.univ.filter fun c : Fin n ↦ α c = ⟨0, hn⟩) = B := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    by_cases hc : c ∈ B
    · exact ⟨fun _ ↦ hc, fun _ ↦ insertFirstBlock_mem hk B hB e β hc⟩
    · have hval : (α c : ℕ) = (β (e.symm ⟨c, hc⟩) : ℕ) + k :=
        insertFirstBlock_notMem hk B hB e β hc
      refine ⟨fun h ↦ absurd h (by change (α c : ℕ) ≠ 0; omega), fun h ↦ absurd h hc⟩
  have hlt_split_fn : ∀ (c₀ : Fin n) (hc₀ : c₀ ∉ B),
      (Finset.univ.filter fun c : Fin n ↦ α c < α c₀) =
        B ∪ (Finset.univ.filter fun c : Fin n ↦ c ∉ B ∧ α c < α c₀) := by
    intro c₀ hc₀
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hc : c ∈ B
    · refine ⟨fun _ ↦ Or.inl hc, fun _ ↦ ?_⟩
      change insertFirstBlock hk B hB e β c < insertFirstBlock hk B hB e β c₀
      rw [Fin.lt_def, insertFirstBlock_mem hk B hB e β hc,
        insertFirstBlock_notMem hk B hB e β hc₀]
      omega
    · simp [hc]
  have hlt_bij_fn : ∀ (t : Fin (n - k)),
      (Finset.univ.filter fun c : Fin n ↦ c ∉ B ∧ α c < α (e t).1).card =
        (Finset.univ.filter fun t' : Fin (n - k) ↦ β t' < β t).card := by
    intro t
    refine Finset.card_bij (fun c hc ↦ e.symm ⟨c, (Finset.mem_filter.mp hc).2.1⟩)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hlt : (α c : ℕ) < (α (e t).1 : ℕ) := Fin.lt_def.mp (Finset.mem_filter.mp hc).2.2
        have h1 : (α c : ℕ) = (β (e.symm ⟨c, (Finset.mem_filter.mp hc).2.1⟩) : ℕ) + k :=
          insertFirstBlock_notMem hk B hB e β _
        have h2 : (α (e t).1 : ℕ) = (β t : ℕ) + k := insertFirstBlock_apply_e hk B hB e β t
        exact Fin.lt_def.mpr (by omega)⟩)
      (fun c₁ _ c₂ _ heq ↦ by
        have h := congrArg (fun x ↦ (e x).1) heq
        simp only [Equiv.apply_symm_apply] at h
        exact h)
      (fun t' ht' ↦ ⟨(e t').1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e t').2, by
        have h1 : (α (e t').1 : ℕ) = (β t' : ℕ) + k := insertFirstBlock_apply_e hk B hB e β t'
        have h2 : (α (e t).1 : ℕ) = (β t : ℕ) + k := insertFirstBlock_apply_e hk B hB e β t
        have hlt : (β t' : ℕ) < (β t : ℕ) := Fin.lt_def.mp (Finset.mem_filter.mp ht').2
        exact Fin.lt_def.mpr (by omega)⟩, by rw [Subtype.coe_eta, e.symm_apply_apply]⟩)
  have hFub : IsFubiniRanking α ↔ IsFubiniRanking β := by
    rw [isFubiniRanking_iff_eq_card_lt, isFubiniRanking_iff_eq_card_lt]
    constructor
    · intro hα t
      have hcard := hα (e t).1
      have hdisj : Disjoint B
          (Finset.univ.filter fun c : Fin n ↦ c ∉ B ∧ α c < α (e t).1) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        exact (Finset.mem_filter.mp hc2).2.1 hc1
      rw [hlt_split_fn (e t).1 (e t).2, Finset.card_union_of_disjoint hdisj, hB, hlt_bij_fn t]
        at hcard
      have ht_val : (α (e t).1 : ℕ) = (β t : ℕ) + k := insertFirstBlock_apply_e hk B hB e β t
      omega
    · intro hβ c
      by_cases hc : c ∈ B
      · have hemp : (Finset.univ.filter fun c' : Fin n ↦ α c' < α c) = ∅ := by
          ext c'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt, Fin.le_def]
          have hval : (α c : ℕ) = 0 := insertFirstBlock_mem hk B hB e β hc
          omega
        have hval : (α c : ℕ) = 0 := insertFirstBlock_mem hk B hB e β hc
        rw [hemp, Finset.card_empty, hval]
      · let t := e.symm ⟨c, hc⟩
        have ht_eq : (e t).1 = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
        have hdisj : Disjoint B
            (Finset.univ.filter fun c' : Fin n ↦ c' ∉ B ∧ α c' < α (e t).1) := by
          rw [Finset.disjoint_left]
          intro c' hc1 hc2
          exact (Finset.mem_filter.mp hc2).2.1 hc1
        have hsp := hlt_split_fn (e t).1 (e t).2
        rw [ht_eq] at hsp
        have hbij := hlt_bij_fn t
        rw [ht_eq] at hbij
        rw [hsp, Finset.card_union_of_disjoint (ht_eq ▸ hdisj), hB, hbij, ← hβ t]
        have hval : (α c : ℕ) = (β t : ℕ) + k := insertFirstBlock_notMem hk B hB e β hc
        omega
  have hcount : (∀ r : Fin n, prefCount α r ≤ ℓ + 1) ↔
      k ≤ ℓ + 1 ∧ ∀ w : Fin (n - k), prefCount β w ≤ ℓ + 1 := by
    constructor
    · intro h
      refine ⟨?_, fun w ↦ ?_⟩
      · have h0 := h ⟨0, hn⟩
        rw [prefCount_def, hzero, hB] at h0
        exact h0
      · have hw_lt : (w : ℕ) + k < n := by have := w.isLt; omega
        have hcard_eq : prefCount β w = prefCount α ⟨w.1 + k, hw_lt⟩ := by
          rw [prefCount_def, prefCount_def]
          refine Finset.card_bij (fun t _ ↦ (e t).1)
            (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
              have h1 : (α (e t).1 : ℕ) = (β t : ℕ) + k := insertFirstBlock_apply_e hk B hB e β t
              have h2 : (β t : ℕ) = w.1 := congrArg Fin.val (Finset.mem_filter.mp ht).2
              change (α (e t).1 : ℕ) = w.1 + k
              omega)⟩)
            (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
            (fun c hc ↦ ?_)
          have hc_eq : (α c : ℕ) = w.1 + k := congrArg Fin.val (Finset.mem_filter.mp hc).2
          have hc_nmem : c ∉ B := fun hcB ↦ by
            have h0 : (α c : ℕ) = 0 := insertFirstBlock_mem hk B hB e β hcB
            omega
          refine ⟨e.symm ⟨c, hc_nmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩,
            congrArg Subtype.val (e.apply_symm_apply ⟨c, hc_nmem⟩)⟩
          have h1 : (α c : ℕ) = (β (e.symm ⟨c, hc_nmem⟩) : ℕ) + k :=
            insertFirstBlock_notMem hk B hB e β hc_nmem
          omega
        rw [hcard_eq]
        exact h _
    · rintro ⟨hk_le, hβ_le⟩ r
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = ⟨0, hn⟩ := Fin.ext hr0
        rw [hr_eq, prefCount_def, hzero, hB]
        exact hk_le
      · by_cases hrk : r.1 < k
        · have h0 : prefCount α r = 0 := by
            rw [prefCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _ hcr
            have hval := congrArg Fin.val hcr
            by_cases hc : c ∈ B
            · have h1 : (α c : ℕ) = 0 := insertFirstBlock_mem hk B hB e β hc
              omega
            · have h1 : (α c : ℕ) = (β (e.symm ⟨c, hc⟩) : ℕ) + k :=
                insertFirstBlock_notMem hk B hB e β hc
              omega
          omega
        · have hr_ge : k ≤ r.1 := by omega
          let w : Fin (n - k) := ⟨r.1 - k, by omega⟩
          have hcard_eq : prefCount α r = prefCount β w := by
            rw [prefCount_def, prefCount_def]
            have hc_nmem : ∀ c : Fin n, α c = r → c ∉ B := fun c hcr hcB ↦ by
              have hval := congrArg Fin.val hcr
              have h1 : (α c : ℕ) = 0 := insertFirstBlock_mem hk B hB e β hcB
              omega
            refine Finset.card_bij
              (fun c hc ↦ e.symm ⟨c, hc_nmem c (Finset.mem_filter.mp hc).2⟩)
              (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
                have hval := congrArg Fin.val (Finset.mem_filter.mp hc).2
                have h1 : (α c : ℕ) =
                    (β (e.symm ⟨c, hc_nmem c (Finset.mem_filter.mp hc).2⟩) : ℕ) + k :=
                  insertFirstBlock_notMem hk B hB e β _
                change (β (e.symm ⟨c, _⟩) : ℕ) = r.1 - k
                omega)⟩)
              (fun c₁ _ c₂ _ heq ↦ by
                have h := congrArg (fun x ↦ (e x).1) heq
                simpa using h)
              (fun t ht ↦ ⟨(e t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
                have h1 : (α (e t).1 : ℕ) = (β t : ℕ) + k := insertFirstBlock_apply_e hk B hB e β t
                have h2 : (β t : ℕ) = r.1 - k := congrArg Fin.val (Finset.mem_filter.mp ht).2
                omega)⟩, by rw [Subtype.coe_eta, e.symm_apply_apply]⟩)
          rw [hcard_eq]
          exact hβ_le w
  rw [isIntervalFubiniRanking_iff, isIntervalFubiniRanking_iff, hFub, hcount]
  tauto

private lemma compl_equiv_card_eq {n k : ℕ} (B : Finset (Fin n)) (hB : B.card = k) :
    Fintype.card {y : Fin n // y ∉ B} = n - k := by
  have h1 : Fintype.card {y : Fin n // y ∉ B} = (Finset.univ \ B).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
    simp
  rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB]

/-- Exact binomial-sum recurrence for `ℓ`-interval Fubini rankings: for every `1 ≤ n` and `ℓ`,
`|(intervalFubiniRankings n ℓ)| =
∑ k ∈ Finset.Icc 1 (min (ℓ + 1) n), n.choose k * (intervalFubiniRankings (n - k) ℓ).card`. -/
theorem card_intervalFubiniRankings_recurrence {n ℓ : ℕ} (hn : 1 ≤ n) :
    (intervalFubiniRankings n ℓ).card =
      ∑ k ∈ Finset.Icc 1 (min (ℓ + 1) n),
        n.choose k * (intervalFubiniRankings (n - k) ℓ).card := by
  let zeroFin : Fin n := ⟨0, hn⟩
  have hmaps : ∀ α ∈ intervalFubiniRankings n ℓ,
      prefCount α zeroFin ∈ Finset.Icc 1 (min (ℓ + 1) n) := by
    intro α hα
    have hα_int := mem_intervalFubiniRankings.mp hα
    rw [Finset.mem_Icc]
    refine ⟨hα_int.1.1 hn, le_min (hα_int.2 zeroFin) ?_⟩
    rw [prefCount_def]
    simpa [Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun c : Fin n ↦ α c = zeroFin)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_icc := Finset.mem_Icc.mp hk
  have hk_pos : 0 < k := hk_icc.1
  have hk_le_ell : k ≤ ℓ + 1 := le_trans hk_icc.2 (min_le_left _ _)
  have hk_le_n : k ≤ n := le_trans hk_icc.2 (min_le_right _ _)
  let e_of : ∀ B : {B : Finset (Fin n) // B ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
      Fin (n - k) ≃ {y : Fin n // y ∉ B.1} :=
    fun B ↦ (Fintype.equivFinOfCardEq
      (compl_equiv_card_eq B.1 (Finset.mem_powersetCard.mp B.2).2)).symm
  have hcard_target :
      ((Finset.univ : Finset (Fin n)).powersetCard k).card *
          (intervalFubiniRankings (n - k) ℓ).card =
        n.choose k * (intervalFubiniRankings (n - k) ℓ).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_target, ← Finset.card_product]
  refine Finset.card_bij
    (fun α hα ↦
      let B : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ α c = zeroFin
      have hα_k : prefCount α zeroFin = k := (Finset.mem_filter.mp hα).2
      have hB_mem : B ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa [prefCount_def, B] using hα_k⟩
      let e := e_of ⟨B, hB_mem⟩
      (B, fun t ↦ ⟨(α (e t).1 : ℕ) - k, by
        have ht_lt := t.isLt
        have hlt := (α (e t).1).isLt
        omega⟩))
    (fun α hα ↦ by
      have hα_mem := (Finset.mem_filter.mp hα).1
      have hα_int := mem_intervalFubiniRankings.mp hα_mem
      have hα_k : prefCount α zeroFin = k := (Finset.mem_filter.mp hα).2
      let B : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ α c = zeroFin
      have hB_card : B.card = k := by simpa [prefCount_def, B] using hα_k
      have hB_mem : B ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩
      let e := e_of ⟨B, hB_mem⟩
      let β : Fin (n - k) → Fin (n - k) := fun t ↦ ⟨(α (e t).1 : ℕ) - k, by
        have ht_lt := t.isLt
        have hlt := (α (e t).1).isLt
        omega⟩
      refine Finset.mem_product.mpr ⟨hB_mem, mem_intervalFubiniRankings.mpr ?_⟩
      have hα_eq : insertFirstBlock hk_le_n B hB_card e β = α := by
        ext c : 1
        rw [Fin.ext_iff]
        by_cases hc : c ∈ B
        · rw [insertFirstBlock_mem hk_le_n B hB_card e β hc]
          exact (congrArg Fin.val (Finset.mem_filter.mp hc).2).symm
        · rw [insertFirstBlock_notMem hk_le_n B hB_card e β hc]
          have hc_ne : α c ≠ zeroFin := fun h ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hge_k : k ≤ (α c : ℕ) := hα_k ▸ firstBlock_ge_of_ne_zero hn hα_int.1 hc_ne
          have hce : (e (e.symm ⟨c, hc⟩)).1 = c :=
            congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
          dsimp only [β]
          rw [hce]
          omega
      have hinst := (insertFirstBlock_spec hk_le_n hk_pos B hB_card e β ℓ).mp
      rw [hα_eq] at hinst
      exact (hinst hα_int).2)
    (fun α₁ hα₁ α₂ hα₂ heq ↦ by
      have h1_int := mem_intervalFubiniRankings.mp (Finset.mem_filter.mp hα₁).1
      have h2_int := mem_intervalFubiniRankings.mp (Finset.mem_filter.mp hα₂).1
      have h1_k : prefCount α₁ zeroFin = k := (Finset.mem_filter.mp hα₁).2
      have h2_k : prefCount α₂ zeroFin = k := (Finset.mem_filter.mp hα₂).2
      have hB_eq : (Finset.univ.filter fun c : Fin n ↦ α₁ c = zeroFin) =
          (Finset.univ.filter fun c : Fin n ↦ α₂ c = zeroFin) :=
        congrArg Prod.fst heq
      let B₁ : {B : Finset (Fin n) // B ∈ (Finset.univ : Finset (Fin n)).powersetCard k} :=
        ⟨Finset.univ.filter fun c ↦ α₁ c = zeroFin,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by simpa [prefCount_def] using h1_k⟩⟩
      let B₂ : {B : Finset (Fin n) // B ∈ (Finset.univ : Finset (Fin n)).powersetCard k} :=
        ⟨Finset.univ.filter fun c ↦ α₂ c = zeroFin,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by simpa [prefCount_def] using h2_k⟩⟩
      have hβ_eq : HEq
          (fun t : Fin (n - k) ↦
            (⟨(α₁ (e_of B₁ t).1 : ℕ) - k,
              by have ht_lt := t.isLt; have hlt := (α₁ (e_of B₁ t).1).isLt; omega⟩ :
              Fin (n - k)))
          (fun t : Fin (n - k) ↦
            (⟨(α₂ (e_of B₂ t).1 : ℕ) - k,
              by have ht_lt := t.isLt; have hlt := (α₂ (e_of B₂ t).1).isLt; omega⟩ :
              Fin (n - k))) :=
        heq_of_eq (congrArg Prod.snd heq)
      ext c : 1
      rw [Fin.ext_iff]
      by_cases hc1 : α₁ c = zeroFin
      · have hc2 : α₂ c = zeroFin := by
          have hc1' : c ∈ Finset.univ.filter fun c : Fin n ↦ α₁ c = zeroFin :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
          rw [hB_eq] at hc1'
          exact (Finset.mem_filter.mp hc1').2
        rw [hc1, hc2]
      · have hc2 : α₂ c ≠ zeroFin := fun h ↦ hc1 (by
          have hc2' : c ∈ Finset.univ.filter fun c : Fin n ↦ α₂ c = zeroFin :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [← hB_eq] at hc2'
          exact (Finset.mem_filter.mp hc2').2)
        have hc1_nmem : c ∉ B₁.1 := fun h ↦ hc1 (Finset.mem_filter.mp h).2
        have hB_sub : B₁ = B₂ := Subtype.ext hB_eq
        let t := (e_of B₁).symm ⟨c, hc1_nmem⟩
        have he_eq : (e_of B₁ t).1 = c :=
          congrArg Subtype.val ((e_of B₁).apply_symm_apply ⟨c, hc1_nmem⟩)
        have he2_eq : (e_of B₂ t).1 = c := by
          have aux : ∀ (X Y : {B : Finset (Fin n) //
              B ∈ (Finset.univ : Finset (Fin n)).powersetCard k}),
              X = Y → (e_of X t).1 = (e_of Y t).1 := by rintro X _ rfl; rfl
          rw [← aux B₁ B₂ hB_sub]
          exact he_eq
        have hval_eq : (α₁ c : ℕ) - k = (α₂ c : ℕ) - k := by
          have ht_eq := congrArg Fin.val (congrFun (eq_of_heq hβ_eq) t)
          dsimp only at ht_eq
          rwa [he_eq, he2_eq] at ht_eq
        have hge1 : k ≤ (α₁ c : ℕ) := h1_k ▸ firstBlock_ge_of_ne_zero hn h1_int.1 hc1
        have hge2 : k ≤ (α₂ c : ℕ) := h2_k ▸ firstBlock_ge_of_ne_zero hn h2_int.1 hc2
        omega)
    (fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hB_mem, hβ_mem⟩
      have hB_card : p.1.card = k := (Finset.mem_powersetCard.mp hB_mem).2
      have hβ_int := mem_intervalFubiniRankings.mp hβ_mem
      let e := e_of ⟨p.1, hB_mem⟩
      let α := insertFirstBlock hk_le_n p.1 hB_card e p.2
      have hα_int : IsIntervalFubiniRanking α ℓ :=
        (insertFirstBlock_spec hk_le_n hk_pos p.1 hB_card e p.2 ℓ).mpr ⟨hk_le_ell, hβ_int⟩
      have hzero_α : (Finset.univ.filter fun c : Fin n ↦ α c = zeroFin) = p.1 := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        by_cases hc : c ∈ p.1
        · exact ⟨fun _ ↦ hc, fun _ ↦ insertFirstBlock_mem hk_le_n p.1 hB_card e p.2 hc⟩
        · have hcval : (α c : ℕ) = (p.2 (e.symm ⟨c, hc⟩) : ℕ) + k :=
            insertFirstBlock_notMem hk_le_n p.1 hB_card e p.2 hc
          have hzero0 : (zeroFin : ℕ) = 0 := rfl
          refine ⟨fun h ↦ by omega, fun h ↦ absurd h hc⟩
      have hk_α : prefCount α zeroFin = k := by
        rw [prefCount_def, hzero_α, hB_card]
      refine ⟨α, Finset.mem_filter.mpr ⟨mem_intervalFubiniRankings.mpr hα_int, hk_α⟩, ?_⟩
      ext1
      · exact hzero_α
      · dsimp only
        have hB_sub_eq : (⟨Finset.univ.filter fun c : Fin n ↦ α c = zeroFin,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              by simpa [prefCount_def] using hk_α⟩⟩ :
            {B : Finset (Fin n) // B ∈ (Finset.univ : Finset (Fin n)).powersetCard k}) =
            ⟨p.1, hB_mem⟩ :=
          Subtype.ext hzero_α
        have he_cong : ∀ X : {B : Finset (Fin n) //
              B ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
            X = ⟨p.1, hB_mem⟩ → ∀ t : Fin (n - k),
              (⟨(α (e_of X t).1 : ℕ) - k, by
                have ht_lt := t.isLt
                have hlt := (α (e_of X t).1).isLt
                omega⟩ : Fin (n - k)) = p.2 t := by
          rintro X rfl t
          rw [Fin.ext_iff]
          dsimp only
          rw [insertFirstBlock_apply_e hk_le_n p.1 hB_card e p.2 t]
          omega
        exact funext (he_cong _ hB_sub_eq))

/-- **Unit Fubini A080599 recurrence** (`arXiv:2603.00693v1`, Section 3, L981):
for all `2 ≤ n`, `|UFR_n| = n * |UFR_{n-1}| + n * (n - 1) / 2 * |UFR_{n-2}|`. -/
theorem card_unitFubiniRankings_recurrence {n : ℕ} (hn : 2 ≤ n) :
    (unitFubiniRankings n).card =
      n * (unitFubiniRankings (n - 1)).card +
        n * (n - 1) / 2 * (unitFubiniRankings (n - 2)).card := by
  rw [unitFubiniRankings_def, card_intervalFubiniRankings_recurrence (by omega)]
  have hmin : min (1 + 1) n = 2 := min_eq_left hn
  rw [hmin]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), Nat.choose_one_right, Nat.choose_two_right]
  rfl

/-- Real-valued **Unit Fubini A080599 recurrence** (`arXiv:2603.00693v1`, L981):
for all `2 ≤ n`, `|UFR_n| = n * |UFR_{n-1}| + n * ((n - 1) / 2) * |UFR_{n-2}|` in `ℝ`. -/
theorem card_unitFubiniRankings_recurrence_real {n : ℕ} (hn : 2 ≤ n) :
    ((unitFubiniRankings n).card : ℝ) =
      (n : ℝ) * ((unitFubiniRankings (n - 1)).card : ℝ) +
        (n : ℝ) * (((n : ℝ) - 1) / 2) * ((unitFubiniRankings (n - 2)).card : ℝ) := by
  have hnat := card_unitFubiniRankings_recurrence hn
  have hdiv2 : 2 ∣ n * (n - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact ⟨(n / 2) * (n - 1), by
        have h : 2 * (n / 2) = n := by omega
        rw [← mul_assoc, h]⟩
    · exact ⟨n * ((n - 1) / 2), by
        have h : 2 * ((n - 1) / 2) = n - 1 := by omega
        rw [mul_left_comm, h]⟩
  have hdiv : (n * (n - 1) / 2 : ℕ) * 2 = n * (n - 1) := Nat.div_mul_cancel hdiv2
  have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (((n : ℝ) - 1) / 2) := by
    have h2' : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2'
    linarith
  have hreal : ((unitFubiniRankings n).card : ℝ) =
      (n : ℝ) * ((unitFubiniRankings (n - 1)).card : ℝ) +
        ((n * (n - 1) / 2 : ℕ) : ℝ) * ((unitFubiniRankings (n - 2)).card : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, hcast]

/-- **Closed formula for unit Fubini rankings** (`arXiv:2603.00693v1`, Section 3, L983):
for every `n : ℕ`,
`|UFR_n| = n! * ((1 + √3) ^ (n + 1) - (1 - √3) ^ (n + 1)) / (2 ^ (n + 1) * √3)`. -/
theorem card_unitFubiniRankings_closed_form (n : ℕ) :
    ((unitFubiniRankings n).card : ℝ) =
      (n.factorial : ℝ) *
        (((1 + Real.sqrt 3) ^ (n + 1) - (1 - Real.sqrt 3) ^ (n + 1)) /
          (2 ^ (n + 1) * Real.sqrt 3)) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  suffices hmul : ∀ m : ℕ,
      ((unitFubiniRankings m).card : ℝ) * (2 ^ (m + 1) * Real.sqrt 3) =
        (m.factorial : ℝ) * ((1 + Real.sqrt 3) ^ (m + 1) - (1 - Real.sqrt 3) ^ (m + 1)) by
    rw [← mul_div_assoc, eq_div_iff (by positivity)]
    exact hmul n
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · have h0 : (unitFubiniRankings 0).card = 1 := by decide
      rw [h0]
      norm_num
      ring
    · have h1 : (unitFubiniRankings 1).card = 1 := by decide
      rw [h1]
      norm_num
      ring
    · have hrec := card_unitFubiniRankings_recurrence_real (n := k + 2) (by omega)
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hm1 : k + 2 - 1 = k + 1 := by omega
      have hm2 : k + 2 - 2 = k := by omega
      rw [hm1, hm2] at hrec
      have hfac1 : ((k + 1).factorial : ℝ) * ((k : ℝ) + 2) = ((k + 2).factorial : ℝ) := by
        have hnat : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
        have hreal : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
          exact_mod_cast hnat
        linarith [hreal]
      have hfac0 : (k.factorial : ℝ) * (((k : ℝ) + 2) * (((k : ℝ) + 1) / 2)) * 2 =
          ((k + 2).factorial : ℝ) := by
        have h21 : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
          rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, mul_assoc]
        have hreal_fac :
            ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          exact_mod_cast h21
        rw [hreal_fac]
        ring
      have hpow_a : (1 + Real.sqrt 3) ^ (k + 3) =
          (1 + Real.sqrt 3) ^ (k + 1) * (2 * (1 + Real.sqrt 3) + 2) := by
        have ha2 : (1 + Real.sqrt 3) ^ 2 = 2 * (1 + Real.sqrt 3) + 2 := by
          calc (1 + Real.sqrt 3) ^ 2
              = 1 + 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by ring
            _ = 1 + 2 * Real.sqrt 3 + 3 := by rw [hsq3]
            _ = 2 * (1 + Real.sqrt 3) + 2 := by ring
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add, ha2]
      have hpow_b : (1 - Real.sqrt 3) ^ (k + 3) =
          (1 - Real.sqrt 3) ^ (k + 1) * (2 * (1 - Real.sqrt 3) + 2) := by
        have hb2 : (1 - Real.sqrt 3) ^ 2 = 2 * (1 - Real.sqrt 3) + 2 := by
          calc (1 - Real.sqrt 3) ^ 2
              = 1 - 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by ring
            _ = 1 - 2 * Real.sqrt 3 + 3 := by rw [hsq3]
            _ = 2 * (1 - Real.sqrt 3) + 2 := by ring
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add, hb2]
      rw [hrec]
      push_cast
      have hexp1 : 2 ^ (k + 3) * Real.sqrt 3 = 2 * (2 ^ (k + 2) * Real.sqrt 3) := by ring
      have hexp0 : 2 ^ (k + 3) * Real.sqrt 3 = 4 * (2 ^ (k + 1) * Real.sqrt 3) := by ring
      have ha_next : (1 + Real.sqrt 3) ^ (k + 2) =
          (1 + Real.sqrt 3) ^ (k + 1) * (1 + Real.sqrt 3) := pow_succ _ _
      have hb_next : (1 - Real.sqrt 3) ^ (k + 2) =
          (1 - Real.sqrt 3) ^ (k + 1) * (1 - Real.sqrt 3) := pow_succ _ _
      calc (((k : ℝ) + 2) * ((unitFubiniRankings (k + 1)).card : ℝ) +
              ((k : ℝ) + 2) * (((k : ℝ) + 2 - 1) / 2) * ((unitFubiniRankings k).card : ℝ)) *
            (2 ^ (k + 3) * Real.sqrt 3)
          = 2 * ((k : ℝ) + 2) *
              (((unitFubiniRankings (k + 1)).card : ℝ) * (2 ^ (k + 2) * Real.sqrt 3)) +
            4 * ((k : ℝ) + 2) * (((k : ℝ) + 1) / 2) *
              (((unitFubiniRankings k).card : ℝ) * (2 ^ (k + 1) * Real.sqrt 3)) := by
            rw [add_mul]
            have hterm1 : ((k : ℝ) + 2) * ((unitFubiniRankings (k + 1)).card : ℝ) *
                (2 ^ (k + 3) * Real.sqrt 3) =
                2 * ((k : ℝ) + 2) *
                  (((unitFubiniRankings (k + 1)).card : ℝ) * (2 ^ (k + 2) * Real.sqrt 3)) := by
              rw [hexp1]; ring
            have hterm2 : ((k : ℝ) + 2) * (((k : ℝ) + 2 - 1) / 2) *
                ((unitFubiniRankings k).card : ℝ) * (2 ^ (k + 3) * Real.sqrt 3) =
                4 * ((k : ℝ) + 2) * (((k : ℝ) + 1) / 2) *
                  (((unitFubiniRankings k).card : ℝ) * (2 ^ (k + 1) * Real.sqrt 3)) := by
              rw [hexp0]; ring
            rw [hterm1, hterm2]
        _ = 2 * ((k : ℝ) + 2) *
              (((k + 1).factorial : ℝ) *
                ((1 + Real.sqrt 3) ^ (k + 2) - (1 - Real.sqrt 3) ^ (k + 2))) +
            4 * ((k : ℝ) + 2) * (((k : ℝ) + 1) / 2) *
              ((k.factorial : ℝ) *
                ((1 + Real.sqrt 3) ^ (k + 1) - (1 - Real.sqrt 3) ^ (k + 1))) := by
            rw [ih1, ih0]
        _ = ((k + 2).factorial : ℝ) *
              ((1 + Real.sqrt 3) ^ (k + 3) - (1 - Real.sqrt 3) ^ (k + 3)) := by
            rw [hpow_a, hpow_b, ha_next, hb_next]
            calc 2 * ((k : ℝ) + 2) * (((k + 1).factorial : ℝ) *
                    ((1 + Real.sqrt 3) ^ (k + 1) * (1 + Real.sqrt 3) -
                      (1 - Real.sqrt 3) ^ (k + 1) * (1 - Real.sqrt 3))) +
                  4 * ((k : ℝ) + 2) * (((k : ℝ) + 1) / 2) * ((k.factorial : ℝ) *
                    ((1 + Real.sqrt 3) ^ (k + 1) - (1 - Real.sqrt 3) ^ (k + 1)))
                = (((k + 1).factorial : ℝ) * ((k : ℝ) + 2)) * (2 *
                    ((1 + Real.sqrt 3) ^ (k + 1) * (1 + Real.sqrt 3) -
                      (1 - Real.sqrt 3) ^ (k + 1) * (1 - Real.sqrt 3))) +
                  ((k.factorial : ℝ) * (((k : ℝ) + 2) * (((k : ℝ) + 1) / 2)) * 2) * (2 *
                    ((1 + Real.sqrt 3) ^ (k + 1) - (1 - Real.sqrt 3) ^ (k + 1))) := by ring
              _ = ((k + 2).factorial : ℝ) *
                    ((1 + Real.sqrt 3) ^ (k + 1) * (2 * (1 + Real.sqrt 3) + 2) -
                      (1 - Real.sqrt 3) ^ (k + 1) * (2 * (1 - Real.sqrt 3) + 2)) := by
                rw [hfac1, hfac0]; ring

end Papers.arxiv_2603_00693
