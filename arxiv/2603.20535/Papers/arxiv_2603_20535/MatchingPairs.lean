module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20535.BalancedSpacedParentheses

import Mathlib.Data.Finset.Sort

/-!
# Matching Pairs and Partial Arm-Leg Realization

This module formalizes the matching-pair extraction algorithm, nested interval-pair
characterization, and unique partial arm-leg diagram realization from Section 3.1.2 of Melissa
Beerbower, Jennifer Elder, Pamela E. Harris, Ilana Lavene,
Lucy Martinez, Adam Martinson, and Molly Oldham, *Lehmer Parking Functions and Their Outcomes*
(`arXiv:2603.20535v1`, `Final_Article_August_2025.tex`), in
zero-indexed coordinates on `Fin n`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2603_20535`:

- **Matching pairs and nested intervals**:
  `IsMatchingPairs`, `isMatchingPairs_def`, `isMatchingPairs_iff`, `instDecidableIsMatchingPairs`,
  `matchingPairs`, `matchingPairs_spec`, `image_fst_matchingPairs`, `image_snd_matchingPairs`,
  `card_matchingPairs`, `le_of_mem_matchingPairs`, `matchingPairs_noncrossing`,
  `matchingPairs_fst_inj`, `matchingPairs_snd_inj`, `matchingPairs_unique`,
  `existsUnique_matchingPairs`, `parenthesisDepth_eq_card_enclosing`,
  `depth_eq_card_enclosing_matchingPairs`, `matchingPairs_covers`, `NestedIntervalPairs`,
  `balancedSpacedParenthesisEquivNestedIntervalPairs`, `matchClose`, `pair_matchClose_mem`,
  `eq_matchClose_of_mem`, `matchClose_mem_right`, `le_matchClose`, `matchClose_inj`,
  `matchingPairsList`, `matchingPairsList_sorted`, `mem_matchingPairsList_iff`,
  `length_matchingPairsList`.
- **Counterexamples for the uncovered matching-pair converse**:
  `isMatchingPairs_not_isBalanced_witness_fin4`,
  `sorted_matchingPairsList_not_isBalanced_witness_fin4`.
- **Unique partial arm-leg realization**:
  `partialArmLegOfBSP`, `mem_points_partialArmLegOfBSP`, `arms_partialArmLegOfBSP`,
  `legs_partialArmLegOfBSP`, `card_points_partialArmLegOfBSP`,
  `isNonIntersecting_partialArmLegOfBSP`, `partialArmLegOfBSP_unique`,
  `existsUnique_partialArmLeg_of_bsp`.

## Source correspondence

Anchored to Section 3.1.2 of
`Final_Article_August_2025.tex` (`arXiv:2603.20535v1`):

- `\label{lem:matching algorithm}`: `matchingPairs`, `matchClose`, `matchingPairsList`,
  `matchingPairsList_sorted`, `mem_matchingPairsList_iff`, `length_matchingPairsList`.
- `\label{lem:matching_pairs_new}`: `IsMatchingPairs`, `matchingPairs_spec`,
  `matchingPairs_unique`, `existsUnique_matchingPairs`, `parenthesisDepth_eq_card_enclosing`,
  `depth_eq_card_enclosing_matchingPairs`, `matchingPairs_covers`, `NestedIntervalPairs`,
  `balancedSpacedParenthesisEquivNestedIntervalPairs`,
  `isMatchingPairs_not_isBalanced_witness_fin4`,
  `sorted_matchingPairsList_not_isBalanced_witness_fin4`.
- `\label{lem:balanced -> non-intersecting partial}`: `partialArmLegOfBSP`,
  `mem_points_partialArmLegOfBSP`, `arms_partialArmLegOfBSP`, `legs_partialArmLegOfBSP`,
  `card_points_partialArmLegOfBSP`, `isNonIntersecting_partialArmLegOfBSP`,
  `partialArmLegOfBSP_unique`, `existsUnique_partialArmLeg_of_bsp`.

## Formalization Notes

- In `arXiv:2603.20535v1`, `\label{lem:matching_pairs_new}` states that the three listed
  interval-matching properties (even with canonical strict sorting `f_i < f_j`) give an
  equivalent definition of a balanced spaced parenthesization, omitting the covering condition
  that every space `i` lies in at least one interval `[f_r, ℓ_r]`; without covering,
  `[(0, 1), (3, 3)]` on `Fin 4` satisfies the sorted matching conditions for `({0, 3}, {1, 3})`
  yet gives `d_2 = 0` (`isMatchingPairs_not_isBalanced_witness_fin4`,
  `sorted_matchingPairsList_not_isBalanced_witness_fin4`).
-/

public section

namespace Papers.arxiv_2603_20535

/-! ### Private arithmetic and finset helpers -/

section Helpers

private lemma rev_le_iff_rev_le {n : ℕ} {a b : Fin n} : a.rev ≤ b ↔ b.rev ≤ a :=
  ⟨fun h ↦ by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h,
    fun h ↦ by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h⟩

private lemma rev_lt_iff_rev_lt {n : ℕ} {a b : Fin n} : a.rev < b ↔ b.rev < a :=
  ⟨fun h ↦ by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h,
    fun h ↦ by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h⟩

private lemma card_image_filter_eq {α β : Type*} [DecidableEq β] (P : Finset α) (f : α → β)
    (S : Finset β) (himg : P.image f = S) (hinj : Set.InjOn f (P : Set α))
    (p : β → Prop) [DecidablePred p] :
    (P.filter fun x ↦ p (f x)).card = (S.filter p).card :=
  Finset.card_bij (fun x _ ↦ f x)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨himg ▸ Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩,
        (Finset.mem_filter.mp hx).2⟩)
    (fun _ hx _ hy h ↦ hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)
    (fun _ hb ↦ by
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ (Finset.mem_filter.mp hb).1)
      exact ⟨x, Finset.mem_filter.mpr ⟨hxP, (Finset.mem_filter.mp hb).2⟩, rfl⟩)

end Helpers

/-! ### 1. Matching pairs and nested interval characterization -/

section MatchingPairs

/-- A finset `pairs ⊆ Fin n × Fin n` is a valid non-crossing matching between opening positions `F`
and closing positions `L` if `Prod.fst` and `Prod.snd` map `pairs` bijectively onto `F` and `L`,
every pair satisfies `p.1 ≤ p.2`, and no two pairs cross (`¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2)`).
-/
@[expose]
def IsMatchingPairs {n : ℕ} (F L : Finset (Fin n)) (pairs : Finset (Fin n × Fin n)) : Prop :=
  pairs.image Prod.fst = F ∧ pairs.image Prod.snd = L ∧
    pairs.card = F.card ∧ F.card = L.card ∧ (∀ p ∈ pairs, p.1 ≤ p.2) ∧
    (∀ p ∈ pairs, ∀ q ∈ pairs, ¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2))

/-- Definitional unfolding of `IsMatchingPairs`. -/
theorem isMatchingPairs_def {n : ℕ} (F L : Finset (Fin n)) (pairs : Finset (Fin n × Fin n)) :
    IsMatchingPairs F L pairs =
      (pairs.image Prod.fst = F ∧ pairs.image Prod.snd = L ∧
        pairs.card = F.card ∧ F.card = L.card ∧ (∀ p ∈ pairs, p.1 ≤ p.2) ∧
        (∀ p ∈ pairs, ∀ q ∈ pairs, ¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2))) := by
  rfl

/-- Equivalence characterization of `IsMatchingPairs`. -/
theorem isMatchingPairs_iff {n : ℕ} {F L : Finset (Fin n)} {pairs : Finset (Fin n × Fin n)} :
    IsMatchingPairs F L pairs ↔
      pairs.image Prod.fst = F ∧ pairs.image Prod.snd = L ∧
        pairs.card = F.card ∧ F.card = L.card ∧ (∀ p ∈ pairs, p.1 ≤ p.2) ∧
        (∀ p ∈ pairs, ∀ q ∈ pairs, ¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2)) := by
  rfl

/-- Computable decidability instance for `IsMatchingPairs`. -/
instance instDecidableIsMatchingPairs {n : ℕ} (F L : Finset (Fin n))
    (pairs : Finset (Fin n × Fin n)) : Decidable (IsMatchingPairs F L pairs) :=
  decidable_of_iff
    (pairs.image Prod.fst = F ∧ pairs.image Prod.snd = L ∧
      pairs.card = F.card ∧ F.card = L.card ∧ (∀ p ∈ pairs, p.1 ≤ p.2) ∧
      (∀ p ∈ pairs, ∀ q ∈ pairs, ¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2)))
    isMatchingPairs_iff.symm

private theorem injOn_fst_of_isMatchingPairs {n : ℕ} {F L : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} (hP : IsMatchingPairs F L P) :
    Set.InjOn Prod.fst (P : Set (Fin n × Fin n)) :=
  Finset.card_image_iff.mp (by rw [hP.1, hP.2.2.1])

private theorem injOn_snd_of_isMatchingPairs {n : ℕ} {F L : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} (hP : IsMatchingPairs F L P) :
    Set.InjOn Prod.snd (P : Set (Fin n × Fin n)) :=
  Finset.card_image_iff.mp (by rw [hP.2.1, ← hP.2.2.2.1, hP.2.2.1])

private def WeakBSP {n : ℕ} (F L : Finset (Fin n)) : Prop :=
  F.card = L.card ∧ ∀ i : Fin n, (L.filter (· ≤ i)).card ≤ (F.filter (· ≤ i)).card

private theorem weakBSP_of_isBalanced {n : ℕ} {F L : Finset (Fin n)}
    (h : IsBalancedSpacedParenthesis F L) : WeakBSP F L := by
  refine ⟨h.1, fun i ↦ ?_⟩
  have hsub : L.filter (· ≤ i) ⊆ insert i (L.filter (· < i)) := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    exact (lt_or_eq_of_le hx.2).elim (fun hlt ↦ Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hx.1, hlt⟩)) fun heq ↦ heq ▸ Finset.mem_insert_self _ _
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hp := h.2 i; rw [parenthesisDepth_def] at hp; omega

/-- The canonical non-crossing matching pairs `(f, ℓ)` extracted from `b`. -/
@[expose]
def matchingPairs {n : ℕ} (b : BalancedSpacedParenthesis n) : Finset (Fin n × Fin n) :=
  Nat.rec (motive := fun _ ↦ Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n))
    (fun _ _ ↦ ∅)
    (fun _ rec F L ↦ if hL : L.Nonempty then let ℓ := L.min' hL
      if hF : (F.filter (· ≤ ℓ)).Nonempty then
        let f := (F.filter (· ≤ ℓ)).max' hF; insert (f, ℓ) (rec (F.erase f) (L.erase ℓ))
      else ∅ else ∅)
    b.right.card b.left b.right

private theorem matchingPairs_go_spec {n : ℕ} :
    ∀ k : ℕ, ∀ (F L : Finset (Fin n)), L.card = k → WeakBSP F L →
      IsMatchingPairs F L
        (Nat.rec (motive := fun _ ↦ Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n))
          (fun _ _ ↦ ∅)
          (fun _ rec F L ↦ if hL : L.Nonempty then let ℓ := L.min' hL
            if hF : (F.filter (· ≤ ℓ)).Nonempty then
              let f := (F.filter (· ≤ ℓ)).max' hF; insert (f, ℓ) (rec (F.erase f) (L.erase ℓ))
            else ∅ else ∅)
          k F L)
  | 0, F, L, hL, hW => by
    have hL0 : L = ∅ := Finset.card_eq_zero.mp hL
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (hW.1.trans hL)
    subst hL0 hF0; simp [IsMatchingPairs]
  | k + 1, F, L, hL, hW => by
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    let ℓ := L.min' hLne; have hℓL : ℓ ∈ L := Finset.min'_mem L hLne
    have hℓ_pos : 0 < (L.filter (· ≤ ℓ)).card :=
      Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨hℓL, le_rfl⟩⟩
    have hFle : (F.filter (· ≤ ℓ)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hℓ_pos (hW.2 ℓ))
    let f := (F.filter (· ≤ ℓ)).max' hFle
    have hf_mem := Finset.mem_filter.mp (Finset.max'_mem _ hFle)
    have hfF : f ∈ F := hf_mem.1; have hfℓ : f ≤ ℓ := hf_mem.2
    let F' := F.erase f; let L' := L.erase ℓ
    have hcF : F'.card = F.card - 1 := Finset.card_erase_of_mem hfF
    have hcL : L'.card = L.card - 1 := Finset.card_erase_of_mem hℓL
    have hW' : WeakBSP F' L' := by
      refine ⟨by have := hW.1; omega, fun i ↦ ?_⟩
      by_cases hi : i < ℓ
      · have hL'0 : L'.filter (· ≤ i) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false,
            not_and, L']
          exact fun ⟨_, hxL⟩ hxi ↦ absurd (Finset.min'_le L x hxL)
            (not_le_of_gt (lt_of_le_of_lt hxi hi))
        rw [hL'0, Finset.card_empty]; exact Nat.zero_le _
      · have hℓi : ℓ ≤ i := le_of_not_gt hi; have hfi : f ≤ i := hfℓ.trans hℓi
        rw [Finset.filter_erase (· ≤ i) f F, Finset.filter_erase (· ≤ i) ℓ L,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hfF, hfi⟩),
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hℓL, hℓi⟩)]
        exact Nat.sub_le_sub_right (hW.2 i) 1
    have hP' := matchingPairs_go_spec k F' L' (by omega) hW'
    change IsMatchingPairs F L (if hL' : L.Nonempty then _ else ∅)
    rw [dite_eq_left hLne]
    change IsMatchingPairs F L (if hF' : (F.filter (· ≤ ℓ)).Nonempty then _ else ∅)
    rw [dite_eq_left hFle]
    change IsMatchingPairs F L (insert (f, ℓ) _)
    have hnotmem : (f, ℓ) ∉ _ := fun hmem ↦
      (Finset.mem_erase.mp (hP'.1 ▸ Finset.mem_image.mpr ⟨(f, ℓ), hmem, rfl⟩)).1 rfl
    refine ⟨?_, ?_, ?_, hW.1, ?_, ?_⟩
    · rw [Finset.image_insert, hP'.1, Finset.insert_erase hfF]
    · rw [Finset.image_insert, hP'.2.1, Finset.insert_erase hℓL]
    · have hposF : 0 < F.card := Finset.card_pos.mpr ⟨f, hfF⟩
      rw [Finset.card_insert_of_notMem hnotmem, hP'.2.2.1]; omega
    · exact fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hfℓ) (hP'.2.2.2.2.1 p)
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact fun h ↦ absurd h.1 (lt_irrefl _)
      · rintro ⟨h1, h2, _⟩
        have hq1F : q.1 ∈ F :=
          (Finset.mem_erase.mp (hP'.1 ▸ Finset.mem_image.mpr ⟨q, hq', rfl⟩)).2
        exact absurd h1 (not_lt_of_ge (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq1F, h2⟩)))
      · rintro ⟨_, _, h3⟩
        have hp2L : p.2 ∈ L :=
          (Finset.mem_erase.mp (hP'.2.1 ▸ Finset.mem_image.mpr ⟨p, hp', rfl⟩)).2
        exact absurd h3 (not_lt_of_ge (Finset.min'_le L _ hp2L))
      · exact hP'.2.2.2.2.2 p hp' q hq'

/-- The canonical `matchingPairs b` satisfies `IsMatchingPairs b.left b.right`. -/
theorem matchingPairs_spec {n : ℕ} (b : BalancedSpacedParenthesis n) :
    IsMatchingPairs b.left b.right (matchingPairs b) :=
  matchingPairs_go_spec b.right.card b.left b.right rfl
    (weakBSP_of_isBalanced ⟨b.card_eq, b.depth_pos⟩)

/-- Image of `matchingPairs b` under `Prod.fst` equals `b.left`. -/
@[simp, grind =]
theorem image_fst_matchingPairs {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (matchingPairs b).image Prod.fst = b.left := (matchingPairs_spec b).1

/-- Image of `matchingPairs b` under `Prod.snd` equals `b.right`. -/
@[simp, grind =]
theorem image_snd_matchingPairs {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (matchingPairs b).image Prod.snd = b.right := (matchingPairs_spec b).2.1

/-- Cardinality of `matchingPairs b` equals `b.left.card`. -/
@[simp, grind =]
theorem card_matchingPairs {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (matchingPairs b).card = b.left.card := (matchingPairs_spec b).2.2.1

/-- Every pair `p ∈ matchingPairs b` satisfies `p.1 ≤ p.2`. -/
theorem le_of_mem_matchingPairs {n : ℕ} {b : BalancedSpacedParenthesis n}
    {p : Fin n × Fin n} (hp : p ∈ matchingPairs b) : p.1 ≤ p.2 :=
  (matchingPairs_spec b).2.2.2.2.1 p hp

/-- The pairs in `matchingPairs b` are non-crossing. -/
theorem matchingPairs_noncrossing {n : ℕ} {b : BalancedSpacedParenthesis n}
    {p q : Fin n × Fin n} (hp : p ∈ matchingPairs b) (hq : q ∈ matchingPairs b) :
    ¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2) :=
  (matchingPairs_spec b).2.2.2.2.2 p hp q hq

/-- `Prod.fst` is injective on `matchingPairs b`. -/
theorem matchingPairs_fst_inj {n : ℕ} (b : BalancedSpacedParenthesis n) :
    Set.InjOn Prod.fst (matchingPairs b : Set (Fin n × Fin n)) :=
  injOn_fst_of_isMatchingPairs (matchingPairs_spec b)

/-- `Prod.snd` is injective on `matchingPairs b`. -/
theorem matchingPairs_snd_inj {n : ℕ} (b : BalancedSpacedParenthesis n) :
    Set.InjOn Prod.snd (matchingPairs b : Set (Fin n × Fin n)) :=
  injOn_snd_of_isMatchingPairs (matchingPairs_spec b)

private theorem fst_le_of_min_snd {n : ℕ} {F L : Finset (Fin n)}
    {P₁ P₂ : Finset (Fin n × Fin n)} (h₁ : IsMatchingPairs F L P₁)
    (h₂ : IsMatchingPairs F L P₂) {hLne : L.Nonempty} {p₁ p₂ : Fin n × Fin n}
    (hp₁ : p₁ ∈ P₁) (hp₂ : p₂ ∈ P₂) (hs1 : p₁.2 = L.min' hLne) (hs2 : p₂.2 = L.min' hLne) :
    p₁.1 ≤ p₂.1 := by
  by_contra hlt; have hlt' : p₂.1 < p₁.1 := lt_of_not_ge hlt
  obtain ⟨q, hq, hq_fst⟩ := Finset.mem_image.mp
    (h₂.1 ▸ h₁.1.symm ▸ Finset.mem_image.mpr ⟨p₁, hp₁, rfl⟩ : p₁.1 ∈ P₂.image Prod.fst)
  have hq_snd_ne : q.2 ≠ L.min' hLne := fun hqℓ ↦ by
    have hqp : q = p₂ := injOn_snd_of_isMatchingPairs h₂ hq hp₂ (hqℓ.trans hs2.symm)
    rw [hqp] at hq_fst; exact absurd (hlt'.trans_eq hq_fst.symm) (lt_irrefl _)
  have hqL : q.2 ∈ L := h₂.2.1 ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩
  exact h₂.2.2.2.2.2 p₂ hp₂ q hq ⟨hq_fst ▸ hlt',
    hs2 ▸ hq_fst ▸ hs1 ▸ h₁.2.2.2.2.1 p₁ hp₁,
    hs2 ▸ lt_of_le_of_ne (Finset.min'_le L q.2 hqL) hq_snd_ne.symm⟩

private theorem erase_isMatchingPairs {n : ℕ} {F L : Finset (Fin n)} {f ℓ : Fin n}
    {P : Finset (Fin n × Fin n)} (hP : IsMatchingPairs F L P) (hfF : f ∈ F) (hℓL : ℓ ∈ L)
    (hmem : (f, ℓ) ∈ P) : IsMatchingPairs (F.erase f) (L.erase ℓ) (P.erase (f, ℓ)) := by
  refine ⟨?_, ?_, ?_, ?_, fun q hq ↦ hP.2.2.2.2.1 q (Finset.erase_subset _ _ hq),
    fun p hp q hq ↦ hP.2.2.2.2.2 p (Finset.erase_subset _ _ hp) q (Finset.erase_subset _ _ hq)⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_erase]; constructor
    · rintro ⟨q, ⟨hqne, hqP⟩, rfl⟩
      exact ⟨fun hqx ↦ hqne (injOn_fst_of_isMatchingPairs hP hqP hmem hqx),
        hP.1 ▸ Finset.mem_image.mpr ⟨q, hqP, rfl⟩⟩
    · rintro ⟨hne, hxF⟩; obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.mp (hP.1.symm ▸ hxF)
      exact ⟨q, ⟨fun hqeq ↦ hne (congrArg Prod.fst hqeq), hqP⟩, rfl⟩
  · ext y; simp only [Finset.mem_image, Finset.mem_erase]; constructor
    · rintro ⟨q, ⟨hqne, hqP⟩, rfl⟩
      exact ⟨fun hqy ↦ hqne (injOn_snd_of_isMatchingPairs hP hqP hmem hqy),
        hP.2.1 ▸ Finset.mem_image.mpr ⟨q, hqP, rfl⟩⟩
    · rintro ⟨hne, hyL⟩; obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.mp (hP.2.1.symm ▸ hyL)
      exact ⟨q, ⟨fun hqeq ↦ hne (congrArg Prod.snd hqeq), hqP⟩, rfl⟩
  · rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem hfF, hP.2.2.1]
  · rw [Finset.card_erase_of_mem hfF, Finset.card_erase_of_mem hℓL, hP.2.2.2.1]

private theorem isMatchingPairs_unique_aux {n : ℕ} :
    ∀ k : ℕ, ∀ {F L : Finset (Fin n)} {P₁ P₂ : Finset (Fin n × Fin n)},
      L.card = k → IsMatchingPairs F L P₁ → IsMatchingPairs F L P₂ → P₁ = P₂
  | 0, F, L, P₁, P₂, hL, h₁, h₂ => by
    have hP1 : P₁ = ∅ := Finset.card_eq_zero.mp (by rw [h₁.2.2.1, h₁.2.2.2.1, hL])
    have hP2 : P₂ = ∅ := Finset.card_eq_zero.mp (by rw [h₂.2.2.1, h₂.2.2.2.1, hL])
    rw [hP1, hP2]
  | k + 1, F, L, P₁, P₂, hL, h₁, h₂ => by
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    let ℓ := L.min' hLne; have hℓL : ℓ ∈ L := Finset.min'_mem L hLne
    obtain ⟨p₁, hp₁, hp₁_snd⟩ := Finset.mem_image.mp (h₁.2.1 ▸ hℓL : ℓ ∈ P₁.image Prod.snd)
    obtain ⟨p₂, hp₂, hp₂_snd⟩ := Finset.mem_image.mp (h₂.2.1 ▸ hℓL : ℓ ∈ P₂.image Prod.snd)
    have hp_eq : p₁ = p₂ := Prod.ext
      (le_antisymm (fst_le_of_min_snd h₁ h₂ hp₁ hp₂ hp₁_snd hp₂_snd)
        (fst_le_of_min_snd h₂ h₁ hp₂ hp₁ hp₂_snd hp₁_snd)) (hp₁_snd.trans hp₂_snd.symm)
    let f := p₁.1; have hfF : f ∈ F := h₁.1 ▸ Finset.mem_image.mpr ⟨p₁, hp₁, rfl⟩
    have hp_pair : p₁ = (f, ℓ) := Prod.ext rfl hp₁_snd
    have hp1_pair : (f, ℓ) ∈ P₁ := hp_pair ▸ hp₁
    have hp2_pair : (f, ℓ) ∈ P₂ := by rw [← hp_pair, hp_eq]; exact hp₂
    have hL'card : (L.erase ℓ).card = k := by have hc := Finset.card_erase_of_mem hℓL; omega
    have hrec := isMatchingPairs_unique_aux k hL'card
      (erase_isMatchingPairs h₁ hfF hℓL hp1_pair) (erase_isMatchingPairs h₂ hfF hℓL hp2_pair)
    rw [← Finset.insert_erase hp1_pair, ← Finset.insert_erase hp2_pair, hrec]

/-- Uniqueness of `matchingPairs`: any `P` satisfying `IsMatchingPairs b.left b.right P` equals
`matchingPairs b`. -/
theorem matchingPairs_unique {n : ℕ} {b : BalancedSpacedParenthesis n}
    {P : Finset (Fin n × Fin n)} (hP : IsMatchingPairs b.left b.right P) :
    P = matchingPairs b :=
  isMatchingPairs_unique_aux b.right.card rfl hP (matchingPairs_spec b)

/-- Existence and uniqueness of non-crossing matching pairs for `b`. -/
theorem existsUnique_matchingPairs {n : ℕ} (b : BalancedSpacedParenthesis n) :
    ∃! P : Finset (Fin n × Fin n), IsMatchingPairs b.left b.right P :=
  ⟨matchingPairs b, matchingPairs_spec b, fun _ hP ↦ matchingPairs_unique hP⟩

/-- For any matching `IsMatchingPairs F L P`, `parenthesisDepth F L i` equals the number of
intervals `[p.1, p.2]` in `P` containing `i`. -/
theorem parenthesisDepth_eq_card_enclosing {n : ℕ} {F L : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} (hP : IsMatchingPairs F L P) (i : Fin n) :
    parenthesisDepth F L i = ((P.filter fun p ↦ p.1 ≤ i ∧ i ≤ p.2).card : ℤ) := by
  have hF := card_image_filter_eq P Prod.fst F hP.1 (injOn_fst_of_isMatchingPairs hP) (· ≤ i)
  have hL := card_image_filter_eq P Prod.snd L hP.2.1 (injOn_snd_of_isMatchingPairs hP) (· < i)
  have hsplit : P.filter (fun p ↦ p.1 ≤ i) =
      P.filter (fun p ↦ p.2 < i) ∪ P.filter (fun p ↦ p.1 ≤ i ∧ i ≤ p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hpP, hp1⟩ ↦ (lt_or_ge p.2 i).elim (fun h ↦ Or.inl ⟨hpP, h⟩)
        (fun h ↦ Or.inr ⟨hpP, hp1, h⟩),
      fun h ↦ h.elim (fun ⟨hpP, hp2⟩ ↦ ⟨hpP, (hP.2.2.2.2.1 p hpP).trans (le_of_lt hp2)⟩)
        fun ⟨hpP, hp1, _⟩ ↦ ⟨hpP, hp1⟩⟩
  have hdisj : Disjoint (P.filter fun p ↦ p.2 < i)
      (P.filter fun p ↦ p.1 ≤ i ∧ i ≤ p.2) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact absurd (Finset.mem_filter.mp hp1).2 (not_lt_of_ge (Finset.mem_filter.mp hp2).2.2)
  rw [parenthesisDepth_def, ← hF, ← hL, hsplit, Finset.card_union_of_disjoint hdisj]; omega

/-- The depth `b.depth i` equals the number of enclosing pairs in `matchingPairs b`. -/
theorem depth_eq_card_enclosing_matchingPairs {n : ℕ} (b : BalancedSpacedParenthesis n)
    (i : Fin n) : b.depth i = ((matchingPairs b).filter fun p ↦ p.1 ≤ i ∧ i ≤ p.2).card := by
  have h := parenthesisDepth_eq_card_enclosing (matchingPairs_spec b) i
  rw [← b.coe_depth] at h; exact Int.ofNat.inj h

/-- Every space `i : Fin n` lies in at least one interval `[p.1, p.2]` of `matchingPairs b`. -/
theorem matchingPairs_covers {n : ℕ} (b : BalancedSpacedParenthesis n) (i : Fin n) :
    ∃ p ∈ matchingPairs b, p.1 ≤ i ∧ i ≤ p.2 := by
  have hpos : 0 < ((matchingPairs b).filter fun p ↦ p.1 ≤ i ∧ i ≤ p.2).card := by
    rw [← depth_eq_card_enclosing_matchingPairs]; exact b.zero_lt_depth i
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

/-- A system of nested covering interval pairs `(f, ℓ)` on `Fin n`: distinct opening coordinates,
distinct closing coordinates, `f ≤ ℓ`, non-crossing nesting, and covering of every space `i`. -/
@[ext]
structure NestedIntervalPairs (n : ℕ) : Type where
  /-- The set of matching `(opening, closing)` pairs `(f, ℓ)`. -/
  pairs : Finset (Fin n × Fin n)
  /-- Opening positions are distinct across pairs. -/
  fst_inj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p = q
  /-- Closing positions are distinct across pairs. -/
  snd_inj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.2 = q.2 → p = q
  /-- Every pair satisfies `p.1 ≤ p.2`. -/
  le_of_mem : ∀ p ∈ pairs, p.1 ≤ p.2
  /-- Pairs do not cross (`¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2)`). -/
  noncrossing : ∀ p ∈ pairs, ∀ q ∈ pairs, ¬ (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2)
  /-- Every space `i : Fin n` lies in at least one interval `[p.1, p.2]`. -/
  covers : ∀ i : Fin n, ∃ p ∈ pairs, p.1 ≤ i ∧ i ≤ p.2
  deriving DecidableEq

private theorem nestedIntervalPairs_isMatchingPairs {n : ℕ} (P : NestedIntervalPairs n) :
    IsMatchingPairs (P.pairs.image Prod.fst) (P.pairs.image Prod.snd) P.pairs := by
  have h1 : (P.pairs.image Prod.fst).card = P.pairs.card := Finset.card_image_iff.mpr P.fst_inj
  have h2 : (P.pairs.image Prod.snd).card = P.pairs.card := Finset.card_image_iff.mpr P.snd_inj
  exact ⟨rfl, rfl, h1.symm, h1.trans h2.symm, P.le_of_mem, P.noncrossing⟩

/-- Bijection between balanced spaced parenthesizations and nested covering interval pairs. -/
def balancedSpacedParenthesisEquivNestedIntervalPairs (n : ℕ) :
    BalancedSpacedParenthesis n ≃ NestedIntervalPairs n where
  toFun b :=
    { pairs := matchingPairs b
      fst_inj := fun _ hp _ hq h ↦ matchingPairs_fst_inj b hp hq h
      snd_inj := fun _ hp _ hq h ↦ matchingPairs_snd_inj b hp hq h
      le_of_mem := fun _ hp ↦ le_of_mem_matchingPairs hp
      noncrossing := fun _ hp _ hq ↦ matchingPairs_noncrossing hp hq
      covers := matchingPairs_covers b }
  invFun P :=
    let hM := nestedIntervalPairs_isMatchingPairs P
    { left := P.pairs.image Prod.fst, right := P.pairs.image Prod.snd, card_eq := hM.2.2.2.1
      depth_pos := fun i ↦ by
        rw [parenthesisDepth_eq_card_enclosing hM i]
        obtain ⟨p, hpP, hp1, hp2⟩ := P.covers i
        exact Int.natCast_pos.mpr
          (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hp1, hp2⟩⟩) }
  left_inv b := by ext x <;> simp only [image_fst_matchingPairs, image_snd_matchingPairs]
  right_inv P := by
    ext p; have hM := nestedIntervalPairs_isMatchingPairs P
    let b' : BalancedSpacedParenthesis n :=
      { left := P.pairs.image Prod.fst, right := P.pairs.image Prod.snd, card_eq := hM.2.2.2.1
        depth_pos := fun i ↦ by
          rw [parenthesisDepth_eq_card_enclosing hM i]
          obtain ⟨q, hqP, hq1, hq2⟩ := P.covers i
          exact Int.natCast_pos.mpr
            (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqP, hq1, hq2⟩⟩) }
    change p ∈ matchingPairs b' ↔ p ∈ P.pairs; rw [← matchingPairs_unique (b := b') hM]

/-- Underlying pairs of `balancedSpacedParenthesisEquivNestedIntervalPairs n b`. -/
@[simp]
theorem balancedSpacedParenthesisEquivNestedIntervalPairs_apply_pairs {n : ℕ}
    (b : BalancedSpacedParenthesis n) :
    (balancedSpacedParenthesisEquivNestedIntervalPairs n b).pairs = matchingPairs b := by
  rfl

/-- Opening positions of `(balancedSpacedParenthesisEquivNestedIntervalPairs n).symm P`. -/
@[simp]
theorem balancedSpacedParenthesisEquivNestedIntervalPairs_symm_apply_left {n : ℕ}
    (P : NestedIntervalPairs n) :
    ((balancedSpacedParenthesisEquivNestedIntervalPairs n).symm P).left =
      P.pairs.image Prod.fst := by
  rfl

/-- Closing positions of `(balancedSpacedParenthesisEquivNestedIntervalPairs n).symm P`. -/
@[simp]
theorem balancedSpacedParenthesisEquivNestedIntervalPairs_symm_apply_right {n : ℕ}
    (P : NestedIntervalPairs n) :
    ((balancedSpacedParenthesisEquivNestedIntervalPairs n).symm P).right =
      P.pairs.image Prod.snd := by
  rfl

/-- Canonical closing position matched to an opening position `f ∈ b.left`. -/
@[expose]
def matchClose {n : ℕ} (b : BalancedSpacedParenthesis n) (f : Fin n) (hf : f ∈ b.left) :
    Fin n :=
  (((matchingPairs b).filter fun p ↦ p.1 = f).image Prod.snd).min' (by
    obtain ⟨p, hpP, hpf⟩ := Finset.mem_image.mp ((image_fst_matchingPairs b).symm ▸ hf)
    exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hpf⟩, rfl⟩⟩)

/-- The pair `(f, matchClose b f hf)` lies in `matchingPairs b`. -/
theorem pair_matchClose_mem {n : ℕ} (b : BalancedSpacedParenthesis n) (f : Fin n)
    (hf : f ∈ b.left) : (f, matchClose b f hf) ∈ matchingPairs b := by
  have hmem := Finset.min'_mem (((matchingPairs b).filter fun p ↦ p.1 = f).image Prod.snd) (by
    obtain ⟨p, hpP, hpf⟩ := Finset.mem_image.mp ((image_fst_matchingPairs b).symm ▸ hf)
    exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hpf⟩, rfl⟩⟩)
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem; rw [Finset.mem_filter] at hp
  exact (Prod.ext hp.2 hpeq : p = (f, matchClose b f hf)) ▸ hp.1

/-- Uniqueness of `matchClose`: any `(f, ℓ) ∈ matchingPairs b` has `ℓ = matchClose b f hf`. -/
theorem eq_matchClose_of_mem {n : ℕ} {b : BalancedSpacedParenthesis n} {f ℓ : Fin n}
    (hf : f ∈ b.left) (hmem : (f, ℓ) ∈ matchingPairs b) : ℓ = matchClose b f hf :=
  congrArg Prod.snd (matchingPairs_fst_inj b hmem (pair_matchClose_mem b f hf) rfl)

/-- `matchClose b f hf` belongs to `b.right`. -/
theorem matchClose_mem_right {n : ℕ} (b : BalancedSpacedParenthesis n) (f : Fin n)
    (hf : f ∈ b.left) : matchClose b f hf ∈ b.right :=
  image_snd_matchingPairs b ▸ Finset.mem_image.mpr
    ⟨(f, matchClose b f hf), pair_matchClose_mem b f hf, rfl⟩

/-- `f ≤ matchClose b f hf` for every `f ∈ b.left`. -/
theorem le_matchClose {n : ℕ} (b : BalancedSpacedParenthesis n) (f : Fin n)
    (hf : f ∈ b.left) : f ≤ matchClose b f hf :=
  le_of_mem_matchingPairs (pair_matchClose_mem b f hf)

/-- Injectivity of `matchClose b`. -/
theorem matchClose_inj {n : ℕ} {b : BalancedSpacedParenthesis n} {f₁ f₂ : Fin n}
    {hf₁ : f₁ ∈ b.left} {hf₂ : f₂ ∈ b.left}
    (h : matchClose b f₁ hf₁ = matchClose b f₂ hf₂) : f₁ = f₂ :=
  congrArg Prod.fst
    (matchingPairs_snd_inj b (pair_matchClose_mem b f₁ hf₁) (pair_matchClose_mem b f₂ hf₂) h)

/-- Canonical list of matching pairs sorted strictly increasingly by opening position `f`. -/
def matchingPairsList {n : ℕ} (b : BalancedSpacedParenthesis n) : List (Fin n × Fin n) :=
  (b.left.sort (· ≤ ·)).map fun f ↦
    if hf : f ∈ b.left then (f, matchClose b f hf) else (f, f)

/-- `matchingPairsList b` is strictly increasing in the opening coordinate `Prod.fst`. -/
theorem matchingPairsList_sorted {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (matchingPairsList b).Pairwise fun p q ↦ p.1 < q.1 := by
  rw [matchingPairsList, List.pairwise_map]
  refine (b.left.sortedLT_sort.pairwise).imp fun {a b'} hab ↦ ?_
  by_cases ha : a ∈ b.left <;> by_cases hb : b' ∈ b.left <;> simp [ha, hb, hab]

/-- Membership in `matchingPairsList b` coincides with membership in `matchingPairs b`. -/
theorem mem_matchingPairsList_iff {n : ℕ} {b : BalancedSpacedParenthesis n}
    {p : Fin n × Fin n} : p ∈ matchingPairsList b ↔ p ∈ matchingPairs b := by
  rw [matchingPairsList, List.mem_map]; constructor
  · rintro ⟨f, hf_sort, rfl⟩
    have hf : f ∈ b.left := (Finset.mem_sort (· ≤ ·)).mp hf_sort
    rw [dite_eq_left hf]; exact pair_matchClose_mem b f hf
  · intro hp
    have hf : p.1 ∈ b.left := image_fst_matchingPairs b ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩
    refine ⟨p.1, (Finset.mem_sort (· ≤ ·)).mpr hf, ?_⟩
    rw [dite_eq_left hf]; exact Prod.ext rfl (eq_matchClose_of_mem hf hp).symm

/-- Length of `matchingPairsList b` equals `b.left.card`. -/
theorem length_matchingPairsList {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (matchingPairsList b).length = b.left.card := by
  rw [matchingPairsList, List.length_map, Finset.length_sort]

/-- Counterexample for the converse claim without covering: at `n = 4`, `P = {(0, 1), (3, 3)}`
satisfies `IsMatchingPairs {0, 3} {1, 3} P` yet `({0, 3}, {1, 3})` fails `d_2 > 0`. -/
theorem isMatchingPairs_not_isBalanced_witness_fin4 :
    IsMatchingPairs ({0, 3} : Finset (Fin 4)) {1, 3}
        ({(0, 1), (3, 3)} : Finset (Fin 4 × Fin 4)) ∧
      ¬ IsBalancedSpacedParenthesis ({0, 3} : Finset (Fin 4)) {1, 3} := by decide

/-- Sorted-list counterexample for the converse claim without covering: at `n = 4`, the list
`[(0, 1), (3, 3)]` satisfies strict sorting `f_i < f_j` and `IsMatchingPairs {0, 3} {1, 3}`,
yet `({0, 3}, {1, 3})` fails `IsBalancedSpacedParenthesis` (`d_2 = 0`). -/
theorem sorted_matchingPairsList_not_isBalanced_witness_fin4 :
    ([(0, 1), (3, 3)] : List (Fin 4 × Fin 4)).Pairwise (fun p q ↦ p.1 < q.1) ∧
      IsMatchingPairs ({0, 3} : Finset (Fin 4)) {1, 3}
        ([(0, 1), (3, 3)] : List (Fin 4 × Fin 4)).toFinset ∧
      ¬ IsBalancedSpacedParenthesis ({0, 3} : Finset (Fin 4)) {1, 3} := by decide

end MatchingPairs

/-! ### 2. Partial arm-leg realization from balanced spaced parenthesizations -/

section PartialArmLegRealization

/-- The unique non-intersecting partial arm-leg diagram associated with `b`, sending `(f, ℓ)` to
`(ℓ, f.rev)`. -/
@[expose]
def partialArmLegOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) : PartialArmLeg n where
  points := (matchingPairs b).image fun p ↦ (p.2, p.1.rev)
  above_antidiag _ hp := by
    obtain ⟨_, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Fin.rev_le_rev.mpr (le_of_mem_matchingPairs hq)
  col_inj _ hp _ hq h := by
    obtain ⟨_, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hq₀, rfl⟩ := Finset.mem_image.mp hq
    rw [matchingPairs_snd_inj b hp₀ hq₀ h]
  row_inj _ hp _ hq h := by
    obtain ⟨_, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hq₀, rfl⟩ := Finset.mem_image.mp hq
    rw [matchingPairs_fst_inj b hp₀ hq₀ (Fin.rev_injective h)]

/-- Membership characterization for the point set of `partialArmLegOfBSP b`. -/
@[simp, grind =]
theorem mem_points_partialArmLegOfBSP {n : ℕ} {b : BalancedSpacedParenthesis n}
    {p : Fin n × Fin n} :
    p ∈ (partialArmLegOfBSP b).points ↔ (p.2.rev, p.1) ∈ matchingPairs b := by
  simp only [partialArmLegOfBSP, Finset.mem_image]
  exact ⟨fun ⟨_, hq, h⟩ ↦ h ▸ by simpa [Fin.rev_rev] using hq,
    fun hp ↦ ⟨(p.2.rev, p.1), hp, Prod.ext rfl (Fin.rev_rev p.2)⟩⟩

/-- The arms of `partialArmLegOfBSP b` coincide with `b.left`. -/
@[simp, grind =]
theorem arms_partialArmLegOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (partialArmLegOfBSP b).arms = b.left := by
  ext a; simp only [PartialArmLeg.mem_arms, mem_points_partialArmLegOfBSP,
    ← image_fst_matchingPairs b, Finset.mem_image]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨(p.2.rev, p.1), hp, h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨(q.2, q.1.rev), by simpa [Fin.rev_rev] using hq, by simp [Fin.rev_rev, h]⟩⟩

/-- The legs of `partialArmLegOfBSP b` coincide with `b.right`. -/
@[simp, grind =]
theorem legs_partialArmLegOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (partialArmLegOfBSP b).legs = b.right := by
  ext i; simp only [PartialArmLeg.mem_legs, mem_points_partialArmLegOfBSP,
    ← image_snd_matchingPairs b, Finset.mem_image]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨(p.2.rev, p.1), hp, h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨(q.2, q.1.rev), by simpa [Fin.rev_rev] using hq, h⟩⟩

/-- Cardinality of `(partialArmLegOfBSP b).points` equals `b.left.card`. -/
@[simp, grind =]
theorem card_points_partialArmLegOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (partialArmLegOfBSP b).points.card = b.left.card := by
  rw [partialArmLegOfBSP, Finset.card_image_of_injOn, card_matchingPairs]
  exact fun _ _ _ _ h ↦ Prod.ext (Fin.rev_injective (congrArg Prod.snd h)) (congrArg Prod.fst h)

/-- `partialArmLegOfBSP b` is non-intersecting. -/
theorem isNonIntersecting_partialArmLegOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (partialArmLegOfBSP b).IsNonIntersecting := by
  intro p hp q hq hpq ⟨h1, h2⟩; rw [mem_points_partialArmLegOfBSP] at hp hq
  exact matchingPairs_noncrossing hp hq
    ⟨rev_lt_iff_rev_lt.mpr (by simpa [Fin.rev_rev] using h2), rev_le_iff_rev_le.mp h1, hpq⟩

/-- Uniqueness of `partialArmLegOfBSP`. -/
theorem partialArmLegOfBSP_unique {n : ℕ} {b : BalancedSpacedParenthesis n}
    {τ : PartialArmLeg n} (hNI : τ.IsNonIntersecting) (hA : τ.arms = b.left)
    (hL : τ.legs = b.right) : τ = partialArmLegOfBSP b := by
  let P : Finset (Fin n × Fin n) := τ.points.image fun p ↦ (p.2.rev, p.1)
  have hM : IsMatchingPairs b.left b.right P := by
    refine ⟨?_, ?_, ?_, b.card_eq, ?_, ?_⟩
    · ext a; simp only [P, Finset.mem_image, ← hA, PartialArmLeg.mem_arms]
      exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h⟩,
        fun ⟨p, hp, h⟩ ↦ ⟨(p.2.rev, p.1), ⟨p, hp, rfl⟩, h⟩⟩
    · ext i; simp only [P, Finset.mem_image, ← hL, PartialArmLeg.mem_legs]
      exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h⟩,
        fun ⟨p, hp, h⟩ ↦ ⟨(p.2.rev, p.1), ⟨p, hp, rfl⟩, h⟩⟩
    · have hPcard : P.card = τ.points.card :=
        Finset.card_image_of_injOn fun p hp q hq h ↦ τ.col_inj p hp q hq (congrArg Prod.snd h)
      have hAcard : b.left.card = τ.points.card := by
        rw [← hA, PartialArmLeg.arms_def]
        exact Finset.card_image_of_injOn fun p hp q hq h ↦
          τ.row_inj p hp q hq (Fin.rev_injective h)
      exact hPcard.trans hAcard.symm
    · intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact rev_le_iff_rev_le.mpr (τ.above_antidiag p hp)
    · intro p₁ hp₁ p₂ hp₂ ⟨h1, h2, h3⟩
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hp₂
      exact hNI q₁ hq₁ q₂ hq₂ h3 ⟨rev_le_iff_rev_le.mpr h2, Fin.rev_lt_rev.mp h1⟩
  have hP_eq : P = matchingPairs b := matchingPairs_unique hM
  ext p; rw [mem_points_partialArmLegOfBSP, ← hP_eq]; simp only [P, Finset.mem_image]
  exact ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hqeq⟩ ↦
    (Prod.ext (congrArg Prod.snd hqeq) (Fin.rev_injective (congrArg Prod.fst hqeq)) : q = p) ▸ hq⟩

/-- Existence and uniqueness of the non-intersecting partial arm-leg diagram associated with `b`,
with cardinality `b.left.card`. -/
theorem existsUnique_partialArmLeg_of_bsp {n : ℕ} (b : BalancedSpacedParenthesis n) :
    ∃! τ : PartialArmLeg n,
      τ.IsNonIntersecting ∧ τ.arms = b.left ∧ τ.legs = b.right ∧ τ.points.card = b.left.card :=
  ⟨partialArmLegOfBSP b, ⟨isNonIntersecting_partialArmLegOfBSP b, arms_partialArmLegOfBSP b,
    legs_partialArmLegOfBSP b, card_points_partialArmLegOfBSP b⟩,
    fun _ h ↦ partialArmLegOfBSP_unique h.1 h.2.1 h.2.2.1⟩

end PartialArmLegRealization

end Papers.arxiv_2603_20535
