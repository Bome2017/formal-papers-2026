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

public import Papers.arxiv_2603_00693.PingalaEnumeration

import Mathlib.Data.Fintype.Perm

/-!
# Section 4 `n = 5, ℓ = 2` Example (`|FR_5(2)| = 530`)

This module computes `Papers.arxiv_2603_00693.compPermCount` (`A(5, c)`) for all `16`
compositions of `5` via `Composition.internalBoundariesOrderIso 5` and the multinomial coarsening
identity (`Papers.arxiv_2603_00693.compPermCount_fin5_witness`), and evaluates Corollary 4.1
at `n = 5, ℓ = 2` to verify `|(intervalFubiniRankings 5 2)| = 530`
(`Papers.arxiv_2603_00693.interval_5_2_witness`).

## Main declarations

- `Papers.arxiv_2603_00693.compPermCount_fin5_witness`: exact values of `A(5, c)` for all `16`
  compositions `c : Composition 5`.
- `Papers.arxiv_2603_00693.interval_5_2_witness`: verification that
  `|(intervalFubiniRankings 5 2)| = 530` via Corollary 4.1.

## Source correspondence

- `Final.tex` (Section 4, `arXiv:2603.00693v1`, L1236–L1292):
  - `compPermCount_fin5_witness`, `interval_5_2_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Section 4 `n = 5, ℓ = 2` computation (`|FR_5(2)| = 530`) -/

private noncomputable def compOfSet5 (s : Finset (Fin 4)) : Composition 5 :=
  OrderDual.ofDual ((Composition.internalBoundariesOrderIso 5).symm s)

private lemma compOfSet5_bijective : Function.Bijective compOfSet5 :=
  OrderDual.ofDual.bijective.comp (Composition.internalBoundariesOrderIso 5).symm.bijective

private lemma compOfSet5_le_iff (s t : Finset (Fin 4)) : compOfSet5 s ≤ compOfSet5 t ↔ t ⊆ s := by
  change OrderDual.toDual (compOfSet5 t) ≤ OrderDual.toDual (compOfSet5 s) ↔ t ⊆ s
  dsimp [compOfSet5]
  exact (Composition.internalBoundariesOrderIso 5).symm.le_iff_le

private lemma compOfSet5_boundaries (s : Finset (Fin 4)) :
    (compOfSet5 s).boundaries = ((compositionAsSetEquiv 5).symm s).boundaries := by
  dsimp [compOfSet5]
  rw [Composition.internalBoundariesOrderIso_symm_apply]
  exact CompositionAsSet.toComposition_boundaries ((compositionAsSetEquiv 5).symm s)

private lemma compOfSet5_eq_of_boundaries {s : Finset (Fin 4)} {c : Composition 5}
    (h : ((compositionAsSetEquiv 5).symm s).boundaries = c.boundaries) :
    compOfSet5 s = c :=
  Composition.boundaries_injective 5 ((compOfSet5_boundaries s).trans h)

private lemma prod_blocksFun_eq_list {n : ℕ} (c : Composition n) (f : ℕ → ℕ) :
    ∏ r : Fin c.length, f (c.blocksFun r) = (c.blocks.map f).prod := by
  rw [← List.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp [Composition.length]) fun i hi₁ hi₂ ↦ ?_
  simp [Composition.blocksFun]

private lemma sum_toFinset_nodup {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (f : α → ℕ) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp ha), ih ht,
      List.map_cons, List.sum_cons]

private lemma compPermCount_compOfSet5_eq (s : Finset (Fin 4)) {c : Composition 5}
    (hc : compOfSet5 s = c) (m : ℕ)
    (hm : 120 / (c.blocks.map Nat.factorial).prod = m) :
    compPermCount 5 c + ∑ t ∈ s.powerset.erase s, compPermCount 5 (compOfSet5 t) = m := by
  have hgt := compPermCount_add_sum_gt c
  have hsum :
      ∑ c' ∈ (Finset.univ.filter (fun c' : Composition 5 ↦ c ≤ c')).erase c,
          compPermCount 5 c' =
        ∑ t ∈ s.powerset.erase s, compPermCount 5 (compOfSet5 t) := by
    refine Finset.sum_bij (fun c' _ ↦
        (Composition.internalBoundariesOrderIso 5) (OrderDual.toDual c'))
      (fun c' hc' ↦ by
        rcases Finset.mem_erase.mp hc' with ⟨hne, hmem⟩
        have hle := (Finset.mem_filter.mp hmem).2
        have hlt : c < c' := lt_of_le_of_ne hle hne.symm
        have hsub :
            (Composition.internalBoundariesOrderIso 5) (OrderDual.toDual c') ⊂ s := by
          have hs_eq : s = (Composition.internalBoundariesOrderIso 5) (OrderDual.toDual c) := by
            rw [← hc]; dsimp [compOfSet5]; simp
          rw [hs_eq]
          exact (Composition.internalBoundariesOrderIso 5).strictMono hlt
        exact Finset.mem_erase.mpr
          ⟨hsub.ne, Finset.mem_powerset.mpr hsub.subset⟩)
      (fun c₁ _ c₂ _ heq ↦
        OrderDual.toDual.injective ((Composition.internalBoundariesOrderIso 5).injective heq))
      (fun t ht ↦ ⟨compOfSet5 t, Finset.mem_erase.mpr ⟨fun h ↦ by
        have ht_ne := (Finset.mem_erase.mp ht).1
        apply ht_ne
        have : compOfSet5 t = compOfSet5 s := h.trans hc.symm
        exact compOfSet5_bijective.1 this,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hc ▸ (compOfSet5_le_iff s t).mpr (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2)⟩⟩,
        by dsimp [compOfSet5]; simp⟩)
      (fun c' _ ↦ by
        congr 1
        dsimp [compOfSet5]
        simp)
  rw [hsum, prod_blocksFun_eq_list c Nat.factorial] at hgt
  exact hgt.trans hm

private lemma compPermCount_compOfSet5_list (s : Finset (Fin 4)) {c : Composition 5}
    (hc : compOfSet5 s = c) (m : ℕ) (hm : 120 / (c.blocks.map Nat.factorial).prod = m)
    (l : List (Finset (Fin 4))) (hl : l.Nodup) (hpow : s.powerset.erase s = l.toFinset) :
    compPermCount 5 c + (l.map fun t ↦ compPermCount 5 (compOfSet5 t)).sum = m := by
  have h := compPermCount_compOfSet5_eq s hc m hm
  rwa [hpow, sum_toFinset_nodup l hl] at h

private lemma compOfSet5_table :
    compOfSet5 ∅ = ⟨[5], by decide, by decide⟩ ∧
      compOfSet5 {3} = ⟨[4, 1], by decide, by decide⟩ ∧
      compOfSet5 {2} = ⟨[3, 2], by decide, by decide⟩ ∧
      compOfSet5 {1} = ⟨[2, 3], by decide, by decide⟩ ∧
      compOfSet5 {0} = ⟨[1, 4], by decide, by decide⟩ ∧
      compOfSet5 {0, 1} = ⟨[1, 1, 3], by decide, by decide⟩ ∧
      compOfSet5 {0, 3} = ⟨[1, 3, 1], by decide, by decide⟩ ∧
      compOfSet5 {2, 3} = ⟨[3, 1, 1], by decide, by decide⟩ ∧
      compOfSet5 {0, 2} = ⟨[1, 2, 2], by decide, by decide⟩ ∧
      compOfSet5 {1, 2} = ⟨[2, 1, 2], by decide, by decide⟩ ∧
      compOfSet5 {1, 3} = ⟨[2, 2, 1], by decide, by decide⟩ ∧
      compOfSet5 {0, 1, 2} = ⟨[1, 1, 1, 2], by decide, by decide⟩ ∧
      compOfSet5 {0, 1, 3} = ⟨[1, 1, 2, 1], by decide, by decide⟩ ∧
      compOfSet5 {0, 2, 3} = ⟨[1, 2, 1, 1], by decide, by decide⟩ ∧
      compOfSet5 {1, 2, 3} = ⟨[2, 1, 1, 1], by decide, by decide⟩ ∧
      compOfSet5 {0, 1, 2, 3} = ⟨[1, 1, 1, 1, 1], by decide, by decide⟩ :=
  ⟨compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide),
    compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide),
    compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide),
    compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide),
    compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide),
    compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide),
    compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide),
    compOfSet5_eq_of_boundaries (by decide), compOfSet5_eq_of_boundaries (by decide)⟩

/-- Exact values of `compPermCount 5 c` (`A(5, c)`) for all `16` compositions of `5`
(`arXiv:2603.00693v1`, L1244–L1255). -/
theorem compPermCount_fin5_witness :
    compPermCount 5 ⟨[5], by decide, by decide⟩ = 1 ∧
      compPermCount 5 ⟨[4, 1], by decide, by decide⟩ = 4 ∧
      compPermCount 5 ⟨[3, 2], by decide, by decide⟩ = 9 ∧
      compPermCount 5 ⟨[2, 3], by decide, by decide⟩ = 9 ∧
      compPermCount 5 ⟨[1, 4], by decide, by decide⟩ = 4 ∧
      compPermCount 5 ⟨[1, 1, 3], by decide, by decide⟩ = 6 ∧
      compPermCount 5 ⟨[1, 3, 1], by decide, by decide⟩ = 11 ∧
      compPermCount 5 ⟨[3, 1, 1], by decide, by decide⟩ = 6 ∧
      compPermCount 5 ⟨[1, 2, 2], by decide, by decide⟩ = 16 ∧
      compPermCount 5 ⟨[2, 1, 2], by decide, by decide⟩ = 11 ∧
      compPermCount 5 ⟨[2, 2, 1], by decide, by decide⟩ = 16 ∧
      compPermCount 5 ⟨[1, 1, 1, 2], by decide, by decide⟩ = 4 ∧
      compPermCount 5 ⟨[1, 1, 2, 1], by decide, by decide⟩ = 9 ∧
      compPermCount 5 ⟨[1, 2, 1, 1], by decide, by decide⟩ = 9 ∧
      compPermCount 5 ⟨[2, 1, 1, 1], by decide, by decide⟩ = 4 ∧
      compPermCount 5 ⟨[1, 1, 1, 1, 1], by decide, by decide⟩ = 1 := by
  obtain ⟨e0, e3, e2, e1, e0', e01, e03, e23, e02, e12, e13, e012, e013, e023, e123, eall⟩ :=
    compOfSet5_table
  have h5 : compPermCount 5 ⟨[5], by decide, by decide⟩ = 1 := by
    have h := compPermCount_compOfSet5_list ∅ e0 1 (by decide) [] (by decide) (by decide)
    simpa using h
  have h41 : compPermCount 5 ⟨[4, 1], by decide, by decide⟩ = 4 := by
    have h := compPermCount_compOfSet5_list {3} e3 5 (by decide) [∅] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, h5] at h; omega
  have h32 : compPermCount 5 ⟨[3, 2], by decide, by decide⟩ = 9 := by
    have h := compPermCount_compOfSet5_list {2} e2 10 (by decide) [∅] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, h5] at h; omega
  have h23 : compPermCount 5 ⟨[2, 3], by decide, by decide⟩ = 9 := by
    have h := compPermCount_compOfSet5_list {1} e1 10 (by decide) [∅] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, h5] at h; omega
  have h14 : compPermCount 5 ⟨[1, 4], by decide, by decide⟩ = 4 := by
    have h := compPermCount_compOfSet5_list {0} e0' 5 (by decide) [∅] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, h5] at h; omega
  have h113 : compPermCount 5 ⟨[1, 1, 3], by decide, by decide⟩ = 6 := by
    have h := compPermCount_compOfSet5_list {0, 1} e01 20 (by decide)
      [∅, {0}, {1}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e0', e1, h5, h14, h23] at h
    omega
  have h131 : compPermCount 5 ⟨[1, 3, 1], by decide, by decide⟩ = 11 := by
    have h := compPermCount_compOfSet5_list {0, 3} e03 20 (by decide)
      [∅, {0}, {3}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e0', e3, h5, h14, h41] at h
    omega
  have h311 : compPermCount 5 ⟨[3, 1, 1], by decide, by decide⟩ = 6 := by
    have h := compPermCount_compOfSet5_list {2, 3} e23 20 (by decide)
      [∅, {2}, {3}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e2, e3, h5, h32, h41] at h
    omega
  have h122 : compPermCount 5 ⟨[1, 2, 2], by decide, by decide⟩ = 16 := by
    have h := compPermCount_compOfSet5_list {0, 2} e02 30 (by decide)
      [∅, {0}, {2}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e0', e2, h5, h14, h32] at h
    omega
  have h212 : compPermCount 5 ⟨[2, 1, 2], by decide, by decide⟩ = 11 := by
    have h := compPermCount_compOfSet5_list {1, 2} e12 30 (by decide)
      [∅, {1}, {2}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e1, e2, h5, h23, h32] at h
    omega
  have h221 : compPermCount 5 ⟨[2, 2, 1], by decide, by decide⟩ = 16 := by
    have h := compPermCount_compOfSet5_list {1, 3} e13 30 (by decide)
      [∅, {1}, {3}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e1, e3, h5, h23, h41] at h
    omega
  have h1112 : compPermCount 5 ⟨[1, 1, 1, 2], by decide, by decide⟩ = 4 := by
    have h := compPermCount_compOfSet5_list {0, 1, 2} e012 60 (by decide)
      [∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e0', e1, e2, e01, e02, e12,
      h5, h14, h23, h32, h113, h122, h212] at h
    omega
  have h1121 : compPermCount 5 ⟨[1, 1, 2, 1], by decide, by decide⟩ = 9 := by
    have h := compPermCount_compOfSet5_list {0, 1, 3} e013 60 (by decide)
      [∅, {0}, {1}, {3}, {0, 1}, {0, 3}, {1, 3}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e0', e1, e3, e01, e03, e13,
      h5, h14, h23, h41, h113, h131, h221] at h
    omega
  have h1211 : compPermCount 5 ⟨[1, 2, 1, 1], by decide, by decide⟩ = 9 := by
    have h := compPermCount_compOfSet5_list {0, 2, 3} e023 60 (by decide)
      [∅, {0}, {2}, {3}, {0, 2}, {0, 3}, {2, 3}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e0', e2, e3, e02, e03, e23,
      h5, h14, h32, h41, h122, h131, h311] at h
    omega
  have h2111 : compPermCount 5 ⟨[2, 1, 1, 1], by decide, by decide⟩ = 4 := by
    have h := compPermCount_compOfSet5_list {1, 2, 3} e123 60 (by decide)
      [∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}] (by decide) (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, e0, e1, e2, e3, e12, e13, e23,
      h5, h23, h32, h41, h212, h221, h311] at h
    omega
  have h11111 : compPermCount 5 ⟨[1, 1, 1, 1, 1], by decide, by decide⟩ = 1 := by
    have hsum := sum_compPermCount_filter_length (n := 5) (k := 5) (by decide) (by decide)
    have hfilt : Finset.univ.filter (fun c : Composition 5 ↦ c.length = 5) =
        {⟨[1, 1, 1, 1, 1], by decide, by decide⟩} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlen
        have hcard : c.boundaries.card = 6 := by
          rw [c.card_boundaries_eq_succ_length, hlen]
        have hbd : c.boundaries = Finset.univ :=
          Finset.eq_univ_of_card c.boundaries (by simpa using hcard)
        apply Composition.boundaries_injective 5
        rw [hbd]
        have hones : (Composition.ones 5).boundaries = Finset.univ := Composition.boundaries_ones 5
        have h1_ones : (⟨[1, 1, 1, 1, 1], by decide, by decide⟩ : Composition 5) =
            Composition.ones 5 := by
          apply Composition.boundaries_injective 5
          rw [hones]
          ext x
          fin_cases x <;> decide
        rw [h1_ones, hones]
      · rintro rfl; rfl
    rw [hfilt, Finset.sum_singleton] at hsum
    have heul : Nat.eulerianNumber 5 (5 - 1) = 1 := Nat.eulerianNumber_pred (by omega)
    exact hsum.trans heul
  exact ⟨h5, h41, h32, h23, h14, h113, h131, h311, h122, h212, h221,
    h1112, h1121, h1211, h2111, h11111⟩

private lemma pingalaWeight_eq_list_prod (c : Composition 5) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ 2 + 1),
        2 ^ (c.blocksFun r - 1)) *
      (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ 2 + 1 < c.blocksFun r),
        pingalaNumber 2 (c.blocksFun r)) =
      (c.blocks.map (pingalaNumber 2)).prod := by
  have h1 :
      (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ 2 + 1),
          2 ^ (c.blocksFun r - 1)) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ 2 + 1),
          pingalaNumber 2 (c.blocksFun r) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    exact (pingalaNumber_of_le 2 (c.blocksFun r) (blocksFun_pos c r)
      (Finset.mem_filter.mp hr).2).symm
  have hfilt : Finset.univ.filter (fun r : Fin c.length ↦ 2 + 1 < c.blocksFun r) =
      Finset.univ.filter (fun r : Fin c.length ↦ ¬ c.blocksFun r ≤ 2 + 1) := by
    ext r; simp [not_le]
  rw [h1, hfilt, Finset.prod_filter_mul_prod_filter_not, ← prod_blocksFun_eq_list]

/-- Section 4 worked example (`arXiv:2603.00693v1`, L1236–L1292): the number of `2`-interval
Fubini rankings with `5` competitors equals `530`, verified via Corollary 4.1. -/
theorem interval_5_2_witness : (intervalFubiniRankings 5 2).card = 530 := by
  rw [card_intervalFubiniRankings_eq_sum_comp (by decide) 2]
  have hcongr :
      (∑ k ∈ Finset.Icc 1 5,
        ∑ c ∈ Finset.univ.filter (fun c : Composition 5 ↦ c.length = k),
          compPermCount 5 c *
            ((∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ 2 + 1),
                2 ^ (c.blocksFun r - 1)) *
              (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ 2 + 1 < c.blocksFun r),
                pingalaNumber 2 (c.blocksFun r)))) =
      ∑ c : Composition 5, compPermCount 5 c * (c.blocks.map (pingalaNumber 2)).prod := by
    have hsplit :
        (∑ k ∈ Finset.Icc 1 5,
          ∑ c ∈ Finset.univ.filter (fun c : Composition 5 ↦ c.length = k),
            compPermCount 5 c *
              ((∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ 2 + 1),
                  2 ^ (c.blocksFun r - 1)) *
                (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ 2 + 1 < c.blocksFun r),
                  pingalaNumber 2 (c.blocksFun r)))) =
        ∑ k ∈ Finset.Icc 1 5,
          ∑ c ∈ Finset.univ.filter (fun c : Composition 5 ↦ c.length = k),
            compPermCount 5 c * (c.blocks.map (pingalaNumber 2)).prod :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        rw [pingalaWeight_eq_list_prod]
    rw [hsplit]
    exact Finset.sum_fiberwise_of_maps_to (fun c _ ↦
      Finset.mem_Icc.mpr ⟨c.length_pos_of_pos (by decide), c.length_le⟩) _
  rw [hcongr]
  have hsum_set :
      (∑ c : Composition 5, compPermCount 5 c * (c.blocks.map (pingalaNumber 2)).prod) =
        ∑ s : Finset (Fin 4),
          compPermCount 5 (compOfSet5 s) *
            ((compOfSet5 s).blocks.map (pingalaNumber 2)).prod := by
    symm
    exact Fintype.sum_bijective compOfSet5 compOfSet5_bijective _ _ (fun _ ↦ rfl)
  rw [hsum_set]
  let L : List (Finset (Fin 4)) :=
    [∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}]
  have huniv4 : (Finset.univ : Finset (Finset (Fin 4))) = L.toFinset := by decide
  change ∑ s ∈ (Finset.univ : Finset (Finset (Fin 4))), _ = 530
  rw [huniv4, sum_toFinset_nodup L (by decide)]
  dsimp only [L]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  obtain ⟨h5, h41, h32, h23, h14, h113, h131, h311, h122, h212, h221,
    h1112, h1121, h1211, h2111, h11111⟩ := compPermCount_fin5_witness
  obtain ⟨e0, e3, e2, e1, e0', e01, e03, e23, e02, e12, e13, e012, e013, e023, e123, eall⟩ :=
    compOfSet5_table
  rw [e0, e0', e1, e2, e3, e01, e02, e03, e12, e13, e23, e012, e013, e023, e123, eall]
  rw [h5, h41, h32, h23, h14, h113, h131, h311, h122, h212, h221,
    h1112, h1121, h1211, h2111, h11111]
  obtain ⟨_, p1, p2, p3, p4, p5⟩ := pingalaNumber_two_witness
  simp [List.map, List.prod, p1, p2, p3, p4, p5]

end Papers.arxiv_2603_00693
