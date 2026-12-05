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

public import Papers.arxiv_2601_10227.MaximalPartitionFamilies
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Weight Lower Bounds and Maximality of Explicit Exceptional Partitions

This module proves the fundamental weight lower bound `T_{L - m - 1} + L ≤ N` for distinct
partitions and proves maximality of `π_n` (`2 ≤ n ≤ 5`), `\widetilde{π}_n` (`n ≥ 6`),
`doubleTailPartition m` (`m ≥ 2`), and `oddTailPartition k` (`k ≥ 3`), establishing
`\widehat{U}_{rep} ⊆ \widetilde{U} \ \bar{U}` for Section 3 of Lorenzo Campioni,
*Unrefinable Partitions into Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.weight_ge_of_mem_distincts`,
  `Papers.arxiv_2601_10227.weight_ge_of_isUnrefinable`: weight lower bounds in terms of
  largest part and missing parts.
- `Papers.arxiv_2601_10227.completePartition_isMaximalUnrefinable`,
  `Papers.arxiv_2601_10227.tildePi_isMaximalUnrefinable`,
  `Papers.arxiv_2601_10227.doubleTailPartition_isMaximalUnrefinable`,
  `Papers.arxiv_2601_10227.oddTailPartition_isMaximalUnrefinable`,
  `Papers.arxiv_2601_10227.repairedWidehatUSet_subset_diff`: maximality of the exceptional
  families.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:757-776` (Proposition 4 maximality half): `repairedWidehatUSet_subset_diff`.

## Formalization Notes

See `Papers/arxiv_2601_10227/MaximalUnrefinable.lean`.
-/

public section

namespace Papers.arxiv_2601_10227

section WeightBoundsAndMaximality

private lemma card_and_sum_sdiff_eq {A B : Finset ℕ} (hc : A.card = B.card) :
    (A \ B).card = (B \ A).card ∧
      (∑ x ∈ A, x) + ∑ y ∈ B \ A, y = (∑ y ∈ B, y) + ∑ x ∈ A \ B, x := by
  have hAd : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hAu : (A \ B) ∪ (A ∩ B) = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hBd : Disjoint (B \ A) (B ∩ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hBu : (B \ A) ∪ (B ∩ A) = B := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hcA : (A \ B).card + (A ∩ B).card = A.card := by
    rw [← Finset.card_union_of_disjoint hAd, hAu]
  have hcB : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint hBd, hBu]
  have hsA : (∑ x ∈ A \ B, x) + ∑ x ∈ A ∩ B, x = ∑ x ∈ A, x := by
    rw [← Finset.sum_union hAd, hAu]
  have hsB : (∑ y ∈ B \ A, y) + ∑ x ∈ A ∩ B, x = ∑ y ∈ B, y := by
    rw [Finset.inter_comm, ← Finset.sum_union hBd, hBu]
  exact ⟨by omega, by omega⟩

private lemma sum_subset_Icc_sdiff_le {A : Finset ℕ} {B m : ℕ} (hsub : A ⊆ Finset.Icc 1 B)
    (hcard : A.card = m) :
    (∑ x ∈ A, x) + (A \ Finset.Icc (B + 1 - m) B).card ≤
      ∑ y ∈ Finset.Icc (B + 1 - m) B, y := by
  let Top := Finset.Icc (B + 1 - m) B
  have hmB : m ≤ B := by
    have := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at this; omega
  have hTop_card : Top.card = m := by dsimp [Top]; rw [Nat.card_Icc]; omega
  obtain ⟨hPQ_card, hsAB⟩ := card_and_sum_sdiff_eq (hcard.trans hTop_card.symm)
  have hP_le : ∑ x ∈ A \ Top, x ≤ (A \ Top).card * (B - m) := by
    simpa using Finset.sum_le_card_nsmul (A \ Top) (fun x ↦ x) (B - m) fun x hx ↦ by
      have hx1 := Finset.mem_Icc.mp (hsub (Finset.mem_sdiff.mp hx).1)
      have hx2 := (Finset.mem_sdiff.mp hx).2
      dsimp [Top] at hx2; rw [Finset.mem_Icc] at hx2; omega
  have hQ_ge : (Top \ A).card * (B + 1 - m) ≤ ∑ y ∈ Top \ A, y := by
    simpa using Finset.card_nsmul_le_sum (Top \ A) (fun y ↦ y) (B + 1 - m) fun y hy ↦ by
      have hy1 := (Finset.mem_sdiff.mp hy).1
      dsimp [Top] at hy1; exact (Finset.mem_Icc.mp hy1).1
  rcases Nat.eq_zero_or_pos (A \ Top).card with h0 | hpos
  · have hP0 : A \ Top = ∅ := Finset.card_eq_zero.mp h0
    have hQ0 : Top \ A = ∅ := Finset.card_eq_zero.mp (hPQ_card.symm.trans h0)
    change (∑ x ∈ A, x) + (A \ Top).card ≤ ∑ y ∈ Top, y
    rw [hP0, hQ0] at hsAB
    rw [h0]
    simp at hsAB
    omega
  · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
    have hx₀_le : 1 ≤ x₀ ∧ x₀ ≤ B - m := by
      have hx1 := Finset.mem_Icc.mp (hsub (Finset.mem_sdiff.mp hx₀).1)
      have hx2 := (Finset.mem_sdiff.mp hx₀).2
      dsimp [Top] at hx2; rw [Finset.mem_Icc] at hx2; omega
    have hmul : (A \ Top).card * (B - m) + (A \ Top).card = (Top \ A).card * (B + 1 - m) := by
      rw [hPQ_card, show B + 1 - m = (B - m) + 1 by omega, Nat.mul_add, mul_one]
    change (∑ x ∈ A, x) + (A \ Top).card ≤ ∑ y ∈ Top, y
    omega

private lemma sum_subset_Icc_deficit_ge_four {A : Finset ℕ} {B m : ℕ}
    (hsub : A ⊆ Finset.Icc 1 B) (hcard : A.card = m)
    (hk : 2 ≤ (A \ Finset.Icc (B + 1 - m) B).card) :
    (∑ x ∈ A, x) + 4 ≤ ∑ y ∈ Finset.Icc (B + 1 - m) B, y := by
  let Top := Finset.Icc (B + 1 - m) B
  change 2 ≤ (A \ Top).card at hk
  have hmB : m ≤ B := by
    have := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at this; omega
  have hTop_card : Top.card = m := by dsimp [Top]; rw [Nat.card_Icc]; omega
  obtain ⟨hPQ_card, hsAB⟩ := card_and_sum_sdiff_eq (hcard.trans hTop_card.symm)
  have hP_mem : ∀ x ∈ A \ Top, 1 ≤ x ∧ x ≤ B - m := fun x hx ↦ by
    have hx1 := Finset.mem_Icc.mp (hsub (Finset.mem_sdiff.mp hx).1)
    have hx2 := (Finset.mem_sdiff.mp hx).2
    dsimp [Top] at hx2; rw [Finset.mem_Icc] at hx2; omega
  have hPne : (A \ Top).Nonempty := Finset.card_pos.mp (by omega)
  let xmax := (A \ Top).max' hPne
  have hxmax_mem : xmax ∈ A \ Top := (A \ Top).max'_mem hPne
  have hxmax_bd := hP_mem xmax hxmax_mem
  have hPerase_ne : ((A \ Top).erase xmax).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxmax_mem]; omega)
  obtain ⟨x₂, hx₂⟩ := hPerase_ne
  have hx₂_bd := hP_mem x₂ (Finset.mem_of_mem_erase hx₂)
  have hx₂_lt : x₂ < xmax := lt_of_le_of_ne
    ((A \ Top).le_max' x₂ (Finset.mem_of_mem_erase hx₂)) (Finset.ne_of_mem_erase hx₂)
  have hc_ge_two : 2 ≤ B - m := by omega
  have hP_sum : ∑ x ∈ A \ Top, x ≤ (B - m) + ((A \ Top).card - 1) * (B - m - 1) := by
    rw [← Finset.add_sum_erase (A \ Top) (fun x ↦ x) hxmax_mem]
    have herase : ∑ x ∈ (A \ Top).erase xmax, x ≤
        ((A \ Top).erase xmax).card * (B - m - 1) := by
      simpa using Finset.sum_le_card_nsmul ((A \ Top).erase xmax) (fun x ↦ x) (B - m - 1)
        fun x hx ↦ by
          have hle := (A \ Top).le_max' x (Finset.mem_of_mem_erase hx)
          have hne := Finset.ne_of_mem_erase hx
          change x ≤ xmax at hle; change x ≠ xmax at hne; omega
    rw [Finset.card_erase_of_mem hxmax_mem] at herase
    omega
  have hQne : (Top \ A).Nonempty := Finset.card_pos.mp (by omega)
  let ymin := (Top \ A).min' hQne
  have hymin_mem : ymin ∈ Top \ A := (Top \ A).min'_mem hQne
  have hymin_bd : B + 1 - m ≤ ymin := by
    have hy1 := (Finset.mem_sdiff.mp hymin_mem).1
    dsimp [Top] at hy1; exact (Finset.mem_Icc.mp hy1).1
  have hQ_sum : (B + 1 - m) + ((Top \ A).card - 1) * (B + 2 - m) ≤ ∑ y ∈ Top \ A, y := by
    rw [← Finset.add_sum_erase (Top \ A) (fun y ↦ y) hymin_mem]
    have herase : ((Top \ A).erase ymin).card * (B + 2 - m) ≤
        ∑ y ∈ (Top \ A).erase ymin, y := by
      simpa using Finset.card_nsmul_le_sum ((Top \ A).erase ymin) (fun y ↦ y) (B + 2 - m)
        fun y hy ↦ by
          have hge := (Top \ A).min'_le y (Finset.mem_of_mem_erase hy)
          have hne := Finset.ne_of_mem_erase hy
          change ymin ≤ y at hge; change y ≠ ymin at hne; omega
    rw [Finset.card_erase_of_mem hymin_mem] at herase
    omega
  have hgap : ((B - m) + ((A \ Top).card - 1) * (B - m - 1)) + 4 ≤
      (B + 1 - m) + ((Top \ A).card - 1) * (B + 2 - m) := by
    rw [← hPQ_card]
    let c := B - m - 1
    let r := (A \ Top).card - 1
    have h1 : B - m = c + 1 := by omega
    have h2 : B + 1 - m = c + 2 := by omega
    have h3 : B + 2 - m = c + 3 := by omega
    have hr : 1 ≤ r := by dsimp [r]; omega
    rw [h1, h2, h3]
    change (c + 1 + r * c) + 4 ≤ c + 2 + r * (c + 3)
    have hring : c + 2 + r * (c + 3) = (c + 1 + r * c) + (1 + 3 * r) := by ring
    omega
  change (∑ x ∈ A, x) + 4 ≤ ∑ y ∈ Top, y
  omega

/-- A subset `A ⊆ Icc 1 B` of cardinality `m` whose sum misses the top interval `Icc (B+1-m) B`
by `d ∈ {1, 2, 3}` differs from that top interval by swapping a single element `u ↦ v = u + d`. -/
theorem eq_insert_erase_of_sum_deficit_le_three {A : Finset ℕ} {B m d : ℕ}
    (hsub : A ⊆ Finset.Icc 1 B) (hcard : A.card = m) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hsum : (∑ x ∈ A, x) + d = ∑ y ∈ Finset.Icc (B + 1 - m) B, y) :
    ∃ u ∈ Finset.Icc 1 (B - m), ∃ v ∈ Finset.Icc (B + 1 - m) B,
      u + d = v ∧ A = insert u ((Finset.Icc (B + 1 - m) B).erase v) := by
  let Top := Finset.Icc (B + 1 - m) B
  have hmB : m ≤ B := by
    have := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at this; omega
  have hTop_card : Top.card = m := by dsimp [Top]; rw [Nat.card_Icc]; omega
  obtain ⟨hPQ_card, _⟩ := card_and_sum_sdiff_eq (hcard.trans hTop_card.symm)
  have hk_not_two : ¬ 2 ≤ (A \ Top).card := by
    intro hk2
    have h4 := sum_subset_Icc_deficit_ge_four hsub hcard hk2
    dsimp [Top] at *; omega
  have hk_ne_zero : (A \ Top).card ≠ 0 := by
    intro h0
    have hsubT : A ⊆ Top := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : A = Top := Finset.eq_of_subset_of_card_le hsubT (by omega)
    change (∑ x ∈ A, x) + d = ∑ y ∈ Top, y at hsum
    rw [heq] at hsum; omega
  have hk1 : (A \ Top).card = 1 := by omega
  have hQ1 : (Top \ A).card = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hk1
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hQ1
  have hu_mem : u ∈ A \ Top := hu ▸ Finset.mem_singleton_self u
  have hv_mem : v ∈ Top \ A := hv ▸ Finset.mem_singleton_self v
  have hu_Icc : u ∈ Finset.Icc 1 (B - m) := by
    have hx1 := Finset.mem_Icc.mp (hsub (Finset.mem_sdiff.mp hu_mem).1)
    have hx2 := (Finset.mem_sdiff.mp hu_mem).2
    dsimp [Top] at hx2; rw [Finset.mem_Icc] at hx2 ⊢; omega
  have hv_Top : v ∈ Top := (Finset.mem_sdiff.mp hv_mem).1
  have hA_eq : A = insert u (Top.erase v) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hzT : z ∈ Top
      · right
        refine ⟨?_, hzT⟩
        intro hzv; subst hzv
        exact (Finset.mem_sdiff.mp hv_mem).2 hz
      · left
        have hzP : z ∈ A \ Top := Finset.mem_sdiff.mpr ⟨hz, hzT⟩
        rw [hu, Finset.mem_singleton] at hzP; exact hzP
    · rintro (rfl | ⟨hzne, hzT⟩)
      · exact (Finset.mem_sdiff.mp hu_mem).1
      · by_contra hzA
        have hzQ : z ∈ Top \ A := Finset.mem_sdiff.mpr ⟨hzT, hzA⟩
        rw [hv, Finset.mem_singleton] at hzQ; exact hzne hzQ
  have hud : u + d = v := by
    have hu_not : u ∉ Top.erase v := fun hmem ↦
      (Finset.mem_sdiff.mp hu_mem).2 (Finset.mem_of_mem_erase hmem)
    have hs1 : ∑ x ∈ A, x = u + ∑ x ∈ Top.erase v, x := by rw [hA_eq, Finset.sum_insert hu_not]
    have hs2 : ∑ y ∈ Top, y = v + ∑ x ∈ Top.erase v, x :=
      (Finset.add_sum_erase Top (fun x ↦ x) hv_Top).symm
    change (∑ x ∈ A, x) + d = ∑ y ∈ Top, y at hsum
    omega
  exact ⟨u, hu_Icc, v, hv_Top, hud, hA_eq⟩

private lemma sum_Icc_top_add_triangular {L m : ℕ} (hL : 1 ≤ L) (hm : m ≤ L - 1) :
    (∑ y ∈ Finset.Icc (L - m) (L - 1), y) + (triangularNumber (L - m - 1) + L) =
      triangularNumber L := by
  have hpart : (Finset.Icc 1 (L - m - 1) ∪ Finset.Icc (L - m) (L - 1)) ∪ {L} =
      Finset.Icc 1 L := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hd1 : Disjoint (Finset.Icc 1 (L - m - 1)) (Finset.Icc (L - m) (L - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hd2 : Disjoint (Finset.Icc 1 (L - m - 1) ∪ Finset.Icc (L - m) (L - 1)) ({L} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  rw [triangularNumber_def L, ← hpart, Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_singleton, ← triangularNumber_def]
  omega

/-- Every missing part of `q` belongs to `Icc 1 (q.largestPart - 1)` when `1 ≤ q.largestPart`. -/
theorem missingParts_subset_Icc_pred {N : ℕ} {q : N.Partition} (hL : 1 ≤ q.largestPart) :
    missingParts q ⊆ Finset.Icc 1 (q.largestPart - 1) := by
  intro x hx
  have h1 := pos_of_mem_missingParts hx
  have h2 := lt_largestPart_of_mem_missingParts hx
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma card_missingParts_le_pred {N : ℕ} {q : N.Partition} (hL : 1 ≤ q.largestPart) :
    (missingParts q).card ≤ q.largestPart - 1 := by
  have := Finset.card_le_card (missingParts_subset_Icc_pred hL)
  rw [Nat.card_Icc] at this
  omega

/-- Fundamental weight lower bound for any partition `q` of `N` into distinct parts with
`1 ≤ q.largestPart`: `T_{L - m - 1} + L ≤ N`, where `L = q.largestPart` and
`m = (missingParts q).card`. -/
theorem weight_ge_of_mem_distincts {N : ℕ} {q : N.Partition} (hq : q ∈ Nat.Partition.distincts N)
    (hL : 1 ≤ q.largestPart) :
    triangularNumber (q.largestPart - (missingParts q).card - 1) + q.largestPart ≤ N := by
  let L := q.largestPart
  let m := (missingParts q).card
  have hm : m ≤ L - 1 := card_missingParts_le_pred hL
  have hsub : missingParts q ⊆ Finset.Icc 1 (L - 1) := missingParts_subset_Icc_pred hL
  have hle := sum_subset_Icc_sdiff_le hsub (rfl : (missingParts q).card = m)
  rw [show L - 1 + 1 - m = L - m by omega] at hle
  have h1 := sum_missingParts_add_weight hq
  rw [← triangularNumber_def] at h1
  have h2 := sum_Icc_top_add_triangular hL hm
  dsimp [L, m] at *
  omega

/-- Equality holds in `weight_ge_of_mem_distincts` if and only if all missing parts are
consecutive at the top of `{1, ..., L - 1}`. -/
theorem weight_eq_iff_missingParts_eq {N : ℕ} {q : N.Partition}
    (hq : q ∈ Nat.Partition.distincts N) (hL : 1 ≤ q.largestPart) :
    N = triangularNumber (q.largestPart - (missingParts q).card - 1) + q.largestPart ↔
      missingParts q = Finset.Icc (q.largestPart - (missingParts q).card) (q.largestPart - 1) := by
  let L := q.largestPart
  let m := (missingParts q).card
  have hm : m ≤ L - 1 := card_missingParts_le_pred hL
  have hsub : missingParts q ⊆ Finset.Icc 1 (L - 1) := missingParts_subset_Icc_pred hL
  have hle := sum_subset_Icc_sdiff_le hsub (rfl : (missingParts q).card = m)
  rw [show L - 1 + 1 - m = L - m by omega] at hle
  have h1 := sum_missingParts_add_weight hq
  rw [← triangularNumber_def] at h1
  have h2 := sum_Icc_top_add_triangular hL hm
  constructor
  · intro hN
    have hcard0 : (missingParts q \ Finset.Icc (L - m) (L - 1)).card = 0 := by
      dsimp [L, m] at *; omega
    have hsubT := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard0)
    exact Finset.eq_of_subset_of_card_le hsubT (by rw [Nat.card_Icc]; omega)
  · intro heq
    dsimp [L, m] at *
    rw [heq] at h1
    omega

/-- Missing-part sum identity under weight deficit `d` above `T_{L - m - 1} + L`. -/
theorem sum_missingParts_eq_of_weight_deficit {N d : ℕ} {q : N.Partition}
    (hq : q ∈ Nat.Partition.distincts N) (hL : 1 ≤ q.largestPart)
    (hN : N = triangularNumber (q.largestPart - (missingParts q).card - 1) + q.largestPart + d) :
    (∑ x ∈ missingParts q, x) + d =
      ∑ y ∈ Finset.Icc (q.largestPart - (missingParts q).card) (q.largestPart - 1), y := by
  have hm : (missingParts q).card ≤ q.largestPart - 1 := card_missingParts_le_pred hL
  have h1 := sum_missingParts_add_weight hq
  rw [← triangularNumber_def] at h1
  have h2 := sum_Icc_top_add_triangular hL hm
  omega

/-- Universal weight lower bound for any unrefinable partition `q` of `N` with
`1 ≤ q.largestPart`: `T_{L - L / 2 - 1} + L ≤ N` where `L = q.largestPart`. -/
theorem weight_ge_of_isUnrefinable {N : ℕ} {q : N.Partition} (hq : IsUnrefinable q)
    (hL : 1 ≤ q.largestPart) :
    triangularNumber (q.largestPart - q.largestPart / 2 - 1) + q.largestPart ≤ N := by
  have hm : (missingParts q).card ≤ q.largestPart / 2 := card_missingParts_le_half_largestPart hq
  have hmono : triangularNumber (q.largestPart - q.largestPart / 2 - 1) ≤
      triangularNumber (q.largestPart - (missingParts q).card - 1) :=
    strictMono_triangularNumber.monotone (by omega)
  have hw := weight_ge_of_mem_distincts (isUnrefinable_iff.mp hq).1 hL
  omega

private lemma minWeightBound_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    triangularNumber (L₁ - L₁ / 2 - 1) + L₁ ≤ triangularNumber (L₂ - L₂ / 2 - 1) + L₂ := by
  have hmono : triangularNumber (L₁ - L₁ / 2 - 1) ≤ triangularNumber (L₂ - L₂ / 2 - 1) :=
    strictMono_triangularNumber.monotone (by omega)
  omega

/-- Contradiction helper: two distinct missing parts summing to `q.largestPart` contradict
unrefinability of `q`. -/
theorem pair_missing_contradiction {N : ℕ} {q : N.Partition} (hq : IsUnrefinable q)
    (hNpos : 0 < N) {a b : ℕ} (ha : a ∈ missingParts q) (hb : b ∈ missingParts q)
    (hab : a < b) (hsum : a + b = q.largestPart) : False :=
  (isUnrefinable_iff_forall_pair_missingParts.mp hq).2 a ha b hb hab
    (hsum ▸ Nat.Partition.largestPart_mem_parts hNpos q)

private lemma deficit_one_contradiction {N : ℕ} {q : N.Partition} (hq : IsUnrefinable q)
    (hNpos : 0 < N) {r : ℕ} (hr : 3 ≤ r) (hL : q.largestPart = 2 * r)
    (hm : (missingParts q).card = r)
    (hN : N = triangularNumber (r - 1) + 2 * r + 1) : False := by
  have hq_dist := (isUnrefinable_iff.mp hq).1
  have hsum := sum_missingParts_eq_of_weight_deficit (d := 1) hq_dist (by omega)
    (by rw [hL, hm]; simpa [show 2 * r - r - 1 = r - 1 by omega] using hN)
  rw [hL, hm, show 2 * r - r = r by omega] at hsum
  have hsub : missingParts q ⊆ Finset.Icc 1 (2 * r - 1) := by
    simpa [hL] using missingParts_subset_Icc_pred (q := q) (by omega)
  obtain ⟨u, hu, v, hv, huv, hM⟩ := eq_insert_erase_of_sum_deficit_le_three (d := 1) hsub hm
    le_rfl (by omega) (by simpa [show 2 * r - 1 + 1 - r = r by omega] using hsum)
  rw [Finset.mem_Icc] at hu hv
  have hu_eq : u = r - 1 := by omega
  have hv_eq : v = r := by omega
  have ha : r - 1 ∈ missingParts q := by rw [hM]; simp [hu_eq]
  have hb : r + 1 ∈ missingParts q := by
    rw [hM, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
    right; omega
  exact pair_missing_contradiction hq hNpos ha hb (by omega) (by omega)

private lemma deficit_two_contradiction {N : ℕ} {q : N.Partition} (hq : IsUnrefinable q)
    (hNpos : 0 < N) {r : ℕ} (hr : 2 ≤ r) (hL : q.largestPart = 2 * r + 1)
    (hm : (missingParts q).card = r)
    (hN : N = triangularNumber r + (2 * r + 1) + 2) : False := by
  have hq_dist := (isUnrefinable_iff.mp hq).1
  have hsum := sum_missingParts_eq_of_weight_deficit (d := 2) hq_dist (by omega)
    (by rw [hL, hm]; simpa [show 2 * r + 1 - r - 1 = r by omega] using hN)
  rw [hL, hm, show 2 * r + 1 - r = r + 1 by omega, show 2 * r + 1 - 1 = 2 * r by omega] at hsum
  have hsub : missingParts q ⊆ Finset.Icc 1 (2 * r) := by
    simpa [hL] using missingParts_subset_Icc_pred (q := q) (by omega)
  obtain ⟨u, hu, v, hv, huv, hM⟩ := eq_insert_erase_of_sum_deficit_le_three (d := 2) hsub hm
    (by omega) (by omega) (by simpa [show 2 * r + 1 - r = r + 1 by omega] using hsum)
  rw [Finset.mem_Icc] at hu hv
  have hcases : (u = r - 1 ∧ v = r + 1) ∨ (u = r ∧ v = r + 2) := by omega
  rcases hcases with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
  · have ha : r - 1 ∈ missingParts q := by rw [hM]; simp [hu_eq]
    have hb : r + 2 ∈ missingParts q := by
      rw [hM, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      right; omega
    exact pair_missing_contradiction hq hNpos ha hb (by omega) (by omega)
  · have ha : r ∈ missingParts q := by rw [hM]; simp [hu_eq]
    have hb : r + 1 ∈ missingParts q := by
      rw [hM, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      right; omega
    exact pair_missing_contradiction hq hNpos ha hb (by omega) (by omega)

/-- For `2 ≤ n ≤ 5`, the complete partition `π_n` is maximal in `U_{T_n}`. -/
theorem completePartition_isMaximalUnrefinable {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    IsMaximalUnrefinable (completePartition n) := by
  refine isMaximalUnrefinable_iff.mpr ⟨completePartition_isUnrefinable n, fun q hq ↦ ?_⟩
  rw [largestPart_completePartition]
  by_contra hlt
  push Not at hlt
  have hm_half : (missingParts q).card ≤ q.largestPart / 2 :=
    card_missingParts_le_half_largestPart hq
  have hq_dist := (isUnrefinable_iff.mp hq).1
  have hw := weight_ge_of_mem_distincts hq_dist (by omega)
  have hw_un := weight_ge_of_isUnrefinable hq (by omega)
  have hTn_val : (n = 2 ∧ triangularNumber n = 3) ∨ (n = 3 ∧ triangularNumber n = 6) ∨
      (n = 4 ∧ triangularNumber n = 10) ∨ (n = 5 ∧ triangularNumber n = 15) := by
    have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [triangularNumber_succ]
  have ht1 : triangularNumber 1 = 1 := by simp
  have ht2 : triangularNumber 2 = 3 := by simp
  have ht3 : triangularNumber 3 = 6 := by simp
  have ht4 : triangularNumber 4 = 10 := by simp
  rcases hTn_val with ⟨rfl, hN⟩ | ⟨rfl, hN⟩ | ⟨rfl, hN⟩ | ⟨rfl, hN⟩
  · have hge := minWeightBound_mono (L₁ := 3) (L₂ := q.largestPart) (by omega)
    rw [show 3 - 3 / 2 - 1 = 1 by rfl] at hge
    omega
  · have hlt5 : q.largestPart < 5 := by
      by_contra h5
      have hge := minWeightBound_mono (L₁ := 5) (L₂ := q.largestPart) (by omega)
      rw [show 5 - 5 / 2 - 1 = 2 by rfl] at hge
      omega
    have hL4 : q.largestPart = 4 := by omega
    have hm2 : (missingParts q).card = 2 := by
      by_contra hm_ne
      have : triangularNumber 2 ≤ triangularNumber (q.largestPart - (missingParts q).card - 1) :=
        strictMono_triangularNumber.monotone (by omega)
      omega
    have hsum := sum_missingParts_eq_of_weight_deficit (d := 1) hq_dist (by omega)
      (by rw [hL4, hm2, show 4 - 2 - 1 = 1 by rfl]; omega)
    rw [hL4, hm2] at hsum
    have hsub : missingParts q ⊆ Finset.Icc 1 3 := by
      simpa [hL4] using missingParts_subset_Icc_pred (q := q) (by omega)
    obtain ⟨u, hu, v, hv, huv, hM⟩ := eq_insert_erase_of_sum_deficit_le_three (d := 1) hsub hm2
      le_rfl (by omega) hsum
    rw [Finset.mem_Icc] at hu hv
    have hu1 : u = 1 := by omega
    have ha : 1 ∈ missingParts q := by rw [hM]; simp [hu1]
    have hb : 3 ∈ missingParts q := by
      rw [hM, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; right; omega
    exact pair_missing_contradiction hq (by omega) ha hb (by omega) (by omega)
  · have hlt7 : q.largestPart < 7 := by
      by_contra h7
      have hge := minWeightBound_mono (L₁ := 7) (L₂ := q.largestPart) (by omega)
      rw [show 7 - 7 / 2 - 1 = 3 by rfl] at hge
      omega
    have hL56 : q.largestPart = 5 ∨ q.largestPart = 6 := by omega
    rcases hL56 with hL5 | hL6
    · have hm2 : (missingParts q).card = 2 := by
        by_contra hm_ne
        have : triangularNumber 3 ≤ triangularNumber (q.largestPart - (missingParts q).card - 1) :=
          strictMono_triangularNumber.monotone (by omega)
        omega
      exact deficit_two_contradiction hq (by omega) (r := 2) (by omega) hL5 hm2 (by omega)
    · have hm3 : (missingParts q).card = 3 := by
        by_contra hm_ne
        have : triangularNumber 3 ≤ triangularNumber (q.largestPart - (missingParts q).card - 1) :=
          strictMono_triangularNumber.monotone (by omega)
        omega
      exact deficit_one_contradiction hq (by omega) (r := 3) (by omega) hL6 hm3
        (by rw [show 3 - 1 = 2 by rfl]; omega)
  · have hlt9 : q.largestPart < 9 := by
      by_contra h9
      have hge := minWeightBound_mono (L₁ := 9) (L₂ := q.largestPart) (by omega)
      rw [show 9 - 9 / 2 - 1 = 4 by rfl] at hge
      omega
    have hL678 : q.largestPart = 6 ∨ q.largestPart = 7 ∨ q.largestPart = 8 := by omega
    rcases hL678 with hL6 | hL7 | hL8
    · have hsum_miss := sum_missingParts_add_weight hq_dist
      rw [hL6, ← triangularNumber_def,
        show triangularNumber 6 = 21 by simp [triangularNumber_succ]] at hsum_miss
      have hm0123 : (missingParts q).card = 0 ∨ (missingParts q).card = 1 ∨
          (missingParts q).card = 2 ∨ (missingParts q).card = 3 := by omega
      rcases hm0123 with hm0 | hm1 | hm2 | hm3
      · rw [Finset.card_eq_zero.mp hm0, Finset.sum_empty] at hsum_miss; omega
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hm1
        have hlt6 := lt_largestPart_of_mem_missingParts (hx ▸ Finset.mem_singleton_self x)
        rw [hx, Finset.sum_singleton] at hsum_miss; omega
      · obtain ⟨a, b, hab, hM⟩ := Finset.card_eq_two.mp hm2
        rw [hM, Finset.sum_pair hab] at hsum_miss
        rcases lt_trichotomy a b with hlt' | rfl | hgt'
        · exact pair_missing_contradiction hq (by omega)
            (hM ▸ Finset.mem_insert_self a {b})
            (hM ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hlt' (by omega)
        · exact absurd rfl hab
        · exact pair_missing_contradiction hq (by omega)
            (hM ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            (hM ▸ Finset.mem_insert_self a {b}) hgt' (by omega)
      · have hsub3 : missingParts q ⊆ Finset.Icc 1 3 := by
          intro z hz
          refine Finset.mem_Icc.mpr ⟨pos_of_mem_missingParts hz, ?_⟩
          by_contra hz4
          have hcard2 : ((missingParts q).erase z).card = 2 := by
            rw [Finset.card_erase_of_mem hz, hm3]
          obtain ⟨u, v, huv, herase⟩ := Finset.card_eq_two.mp hcard2
          have hu1 : 1 ≤ u := pos_of_mem_missingParts
            (Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_self u {v}))
          have hv1 : 1 ≤ v := pos_of_mem_missingParts
            (Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_of_mem
              (Finset.mem_singleton_self v)))
          have hs := (Finset.add_sum_erase (missingParts q) (fun x ↦ x) hz).symm
          rw [herase, Finset.sum_pair huv] at hs
          omega
        have hM_eq : missingParts q = Finset.Icc 1 3 :=
          Finset.eq_of_subset_of_card_le hsub3 (by rw [hm3]; decide)
        have h4_mem : 4 ∈ q.parts := by
          by_contra h4not
          have : 4 ∈ missingParts q := mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, h4not⟩
          rw [hM_eq, Finset.mem_Icc] at this; omega
        exact (isUnrefinable_iff_forall_pair_missingParts.mp hq).2
          1 (by rw [hM_eq, Finset.mem_Icc]; omega) 3 (by rw [hM_eq, Finset.mem_Icc]; omega)
          (by omega) h4_mem
    · have hm3 : (missingParts q).card = 3 := by
        by_contra hm_ne
        have : triangularNumber 4 ≤ triangularNumber (q.largestPart - (missingParts q).card - 1) :=
          strictMono_triangularNumber.monotone (by omega)
        omega
      exact deficit_two_contradiction hq (by omega) (r := 3) (by omega) hL7 hm3 (by omega)
    · have hm4 : (missingParts q).card = 4 := by
        by_contra hm_ne
        have : triangularNumber 4 ≤ triangularNumber (q.largestPart - (missingParts q).card - 1) :=
          strictMono_triangularNumber.monotone (by omega)
        omega
      exact deficit_one_contradiction hq (by omega) (r := 4) (by omega) hL8 hm4
        (by rw [show 4 - 1 = 3 by rfl]; omega)

/-- For every `n ≥ 6`, `\widetilde{π}_n` is maximal in `U_{T_n}`. -/
theorem tildePi_isMaximalUnrefinable {n : ℕ} (hn : 6 ≤ n) :
    IsMaximalUnrefinable (tildePi n hn) := by
  refine isMaximalUnrefinable_iff.mpr ⟨tildePi_isUnrefinable hn, fun q hq ↦ ?_⟩
  rw [largestPart_tildePi]
  by_contra hlt
  push Not at hlt
  have hm_half : (missingParts q).card ≤ q.largestPart / 2 :=
    card_missingParts_le_half_largestPart hq
  have hTn_pos : 0 < triangularNumber n := by
    have := strictMono_triangularNumber (show 0 < n by omega)
    simpa using this
  have hTn_step1 : triangularNumber (n - 1) = triangularNumber (n - 2) + (n - 1) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, triangularNumber_succ]
    omega
  have hTn_step : triangularNumber n = triangularNumber (n - 2) + (2 * n - 1) := by
    have h2 : triangularNumber n = triangularNumber (n - 1) + n := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, triangularNumber_succ]
      omega
    omega
  have hw := weight_ge_of_mem_distincts (isUnrefinable_iff.mp hq).1 (by omega)
  have hw_un := weight_ge_of_isUnrefinable hq (by omega)
  have hlt_top : q.largestPart < 2 * n - 1 := by
    by_contra hge
    have hmb := minWeightBound_mono (L₁ := 2 * n - 1) (L₂ := q.largestPart) (by omega)
    rw [show (2 * n - 1) - (2 * n - 1) / 2 - 1 = n - 1 by omega] at hmb
    omega
  have hL_cases : q.largestPart = 2 * n - 3 ∨ q.largestPart = 2 * n - 2 := by omega
  rcases hL_cases with hL1 | hL2
  · have hm_eq : (missingParts q).card = n - 2 := by
      by_contra hm_ne
      have : triangularNumber (n - 1) ≤
          triangularNumber (q.largestPart - (missingParts q).card - 1) :=
        strictMono_triangularNumber.monotone (by omega)
      omega
    exact deficit_two_contradiction hq hTn_pos (r := n - 2) (by omega)
      (by omega) hm_eq (by omega)
  · have hm_eq : (missingParts q).card = n - 1 := by
      by_contra hm_ne
      have : triangularNumber (n - 1) ≤
          triangularNumber (q.largestPart - (missingParts q).card - 1) :=
        strictMono_triangularNumber.monotone (by omega)
      omega
    exact deficit_one_contradiction hq hTn_pos (r := n - 1) (by omega)
      (by omega) hm_eq (by rw [show n - 1 - 1 = n - 2 by omega]; omega)

private lemma nearTriangularNumber_add_two_three (m : ℕ) :
    nearTriangularNumber (m + 2) 3 = triangularNumber m + 2 * m := by
  rw [nearTriangularNumber_def, triangularNumber_succ, triangularNumber_succ]
  omega

private lemma nearTriangularNumber_two_mul_four {k : ℕ} (hk : 2 ≤ k) :
    nearTriangularNumber (2 * k) 4 = triangularNumber (2 * k - 2) + (4 * k - 5) := by
  have h1 : triangularNumber (2 * k - 1) = triangularNumber (2 * k - 2) + (2 * k - 1) := by
    conv_lhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, triangularNumber_succ]
    omega
  have h2 : triangularNumber (2 * k) = triangularNumber (2 * k - 1) + 2 * k := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, triangularNumber_succ]
    omega
  rw [nearTriangularNumber_def]
  omega

/-- For every `m ≥ 2`, `doubleTailPartition m hm` is maximal in `U_{T_{m + 2, 3}}`. -/
theorem doubleTailPartition_isMaximalUnrefinable {m : ℕ} (hm : 2 ≤ m) :
    IsMaximalUnrefinable (doubleTailPartition m hm) := by
  refine isMaximalUnrefinable_iff.mpr ⟨doubleTailPartition_isUnrefinable hm, fun q hq ↦ ?_⟩
  rw [largestPart_doubleTailPartition]
  by_contra hlt
  push Not at hlt
  have hw_un := weight_ge_of_isUnrefinable hq (by omega)
  have hmb := minWeightBound_mono (L₁ := 2 * m + 1) (L₂ := q.largestPart) (by omega)
  rw [show (2 * m + 1) - (2 * m + 1) / 2 - 1 = m by omega] at hmb
  have hN := nearTriangularNumber_add_two_three m
  omega

/-- For every `k ≥ 3`, `oddTailPartition k hk` is maximal in `U_{T_{2k, 4}}`. -/
theorem oddTailPartition_isMaximalUnrefinable {k : ℕ} (hk : 3 ≤ k) :
    IsMaximalUnrefinable (oddTailPartition k hk) := by
  refine isMaximalUnrefinable_iff.mpr ⟨oddTailPartition_isUnrefinable hk, fun q hq ↦ ?_⟩
  rw [largestPart_oddTailPartition]
  by_contra hlt
  push Not at hlt
  let r := 2 * k - 2
  have hN_eq : nearTriangularNumber (2 * k) 4 = triangularNumber r + (2 * r - 1) := by
    rw [nearTriangularNumber_two_mul_four (by omega)]; dsimp [r]; omega
  have hw_un := weight_ge_of_isUnrefinable hq (by omega)
  have hlt_top : q.largestPart < 2 * r + 1 := by
    by_contra hge
    have hmb := minWeightBound_mono (L₁ := 2 * r + 1) (L₂ := q.largestPart) (by omega)
    rw [show (2 * r + 1) - (2 * r + 1) / 2 - 1 = r by omega] at hmb
    omega
  have hL_eq : q.largestPart = 2 * r := by dsimp [r] at *; omega
  have hm_half : (missingParts q).card ≤ r := by
    have := card_missingParts_le_half_largestPart hq
    rw [hL_eq] at this; omega
  have hm_eq : (missingParts q).card = r := by
    by_contra hm_ne
    have hw := weight_ge_of_mem_distincts (isUnrefinable_iff.mp hq).1 (by omega)
    rw [hL_eq] at hw
    have hmono : triangularNumber r ≤ triangularNumber (2 * r - (missingParts q).card - 1) :=
      strictMono_triangularNumber.monotone (by omega)
    omega
  let f : ℕ → ℕ := fun x ↦ if x ≤ r then x else 2 * r - x
  have hf_maps : Set.MapsTo f (missingParts q) (Finset.Icc 1 r) := by
    intro x hx
    have h1 := pos_of_mem_missingParts hx
    have h2 := lt_largestPart_of_mem_missingParts hx
    dsimp [f]
    rw [Finset.mem_coe, Finset.mem_Icc]
    split_ifs <;> omega
  have hf_inj : Set.InjOn f (missingParts q) := by
    intro x hx y hy hxy
    have hxl : x < 2 * r := hL_eq ▸ lt_largestPart_of_mem_missingParts hx
    have hyl : y < 2 * r := hL_eq ▸ lt_largestPart_of_mem_missingParts hy
    dsimp [f] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact hxy
    · have hne : 2 * x ≠ q.largestPart := by omega
      have hy_eq : y = q.largestPart - x := by omega
      exact absurd (hy_eq ▸ sub_mem_parts_of_mem_missingParts hq hx hne)
        (mem_missingParts_iff.mp hy).2
    · have hne : 2 * y ≠ q.largestPart := by omega
      have hx_eq : x = q.largestPart - y := by omega
      exact absurd (hx_eq ▸ sub_mem_parts_of_mem_missingParts hq hy hne)
        (mem_missingParts_iff.mp hx).2
    · omega
  have himg_sub : (missingParts q).image f ⊆ Finset.Icc 1 r := Finset.image_subset_iff.mpr hf_maps
  have himg_eq : (missingParts q).image f = Finset.Icc 1 r :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn hf_inj, hm_eq, Nat.card_Icc]; omega)
  have hsum_f : ∑ x ∈ missingParts q, f x = triangularNumber r := by
    calc
      ∑ x ∈ missingParts q, f x = ∑ y ∈ (missingParts q).image f, y :=
        (Finset.sum_image (f := fun y ↦ y) hf_inj).symm
      _ = triangularNumber r := by rw [himg_eq, triangularNumber_def]
  have heven_term : ∀ x ∈ missingParts q, 2 ∣ x + f x := by
    intro x hx
    have hxl : x < 2 * r := hL_eq ▸ lt_largestPart_of_mem_missingParts hx
    dsimp [f]
    split_ifs with h1
    · exact ⟨x, by omega⟩
    · exact ⟨r, by omega⟩
  have heven_sum : 2 ∣ (∑ x ∈ missingParts q, x) + triangularNumber r := by
    rw [← hsum_f, ← Finset.sum_add_distrib]
    exact Finset.dvd_sum heven_term
  have hsum_miss := sum_missingParts_add_weight (isUnrefinable_iff.mp hq).1
  rw [hL_eq, ← triangularNumber_def] at hsum_miss
  have heven_T2r : 2 ∣ triangularNumber (2 * r) := by
    refine ⟨(k - 1) * (4 * k - 3), ?_⟩
    have h2 := two_mul_triangularNumber (2 * r)
    have hr_def : 2 * r = 4 * k - 4 := by dsimp [r]; omega
    rw [hr_def] at h2 ⊢
    have hring : (4 * k - 4) * (4 * k - 4 + 1) = 2 * (2 * ((k - 1) * (4 * k - 3))) := by
      have hk1 : 4 * k - 4 = 4 * (k - 1) := by omega
      have hk3 : 4 * k - 3 = 4 * (k - 1) + 1 := by omega
      rw [hk1, hk3]
      ring
    omega
  obtain ⟨c₁, hc₁⟩ := heven_sum
  obtain ⟨c₂, hc₂⟩ := heven_T2r
  have hr_even : 2 * r = 4 * k - 4 := by dsimp [r]; omega
  omega

/-- Every member of `\widehat{U}_{rep}` is maximal unrefinable and does not achieve `⌊λ_t / 2⌋`
missing parts (`\widehat{U}_{rep} ⊆ \widetilde{U} \ \bar{U}`). -/
theorem repairedWidehatUSet_subset_diff :
    repairedWidehatUSet ⊆ maximalUnrefinableSet \ maxMissingUnrefinableSet := by
  intro x hx
  rw [repairedWidehatUSet_def] at hx
  rcases hx with ⟨n, hn2, hn5, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩
  · refine ⟨mem_maximalUnrefinableSet_iff.mpr (completePartition_isMaximalUnrefinable hn2 hn5), ?_⟩
    rw [mem_maxMissingUnrefinableSet_iff, isMaxMissingUnrefinable_iff,
      missingParts_completePartition, Finset.card_empty, largestPart_completePartition]
    omega
  · refine ⟨mem_maximalUnrefinableSet_iff.mpr (tildePi_isMaximalUnrefinable hn), ?_⟩
    rw [mem_maxMissingUnrefinableSet_iff, isMaxMissingUnrefinable_iff,
      card_missingParts_tildePi, largestPart_tildePi]
    omega
  · refine ⟨mem_maximalUnrefinableSet_iff.mpr (doubleTailPartition_isMaximalUnrefinable hm), ?_⟩
    rw [mem_maxMissingUnrefinableSet_iff, isMaxMissingUnrefinable_iff,
      card_missingParts_doubleTailPartition, largestPart_doubleTailPartition]
    omega
  · refine ⟨mem_maximalUnrefinableSet_iff.mpr (oddTailPartition_isMaximalUnrefinable hk), ?_⟩
    rw [mem_maxMissingUnrefinableSet_iff, isMaxMissingUnrefinable_iff,
      card_missingParts_oddTailPartition, largestPart_oddTailPartition]
    omega

end WeightBoundsAndMaximality

end Papers.arxiv_2601_10227
