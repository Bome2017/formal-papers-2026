module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26335.MultiArrays
public import Papers.arxiv_2606_26335.Necessity

import PaperLib.Combinatorics.Network.LaminarRounding
import Mathlib.Tactic.Linarith

/-!
# Multi-Array Row/Column Splitting via Nash-Williams' Laminar Rounding (Lemma 2.2)

Formalizes multi-array transpose symmetry, the integer peeling arithmetic for splitting weighted
multi-rows, and Lemma 2.2 (`arXiv_Embedding_Equitable_Rectangles.tex:487-589`): starting from a
valid initial `min n (r + 1) × min n (s + 1)` multi-array completion `T`, iterative row and column
splitting using Nash-Williams' two-laminar-family rounding theorem
(`Finset.exists_subset_floor_le_card_inter_le_ceil`) produces a valid `(r + v) × (s + w)`
multi-array completion for every `min 1 (n - r) ≤ v ≤ n - r` and `min 1 (n - s) ≤ w ≤ n - s` (in
particular `v = n - r`, `w = n - s`, yielding an `n × n` equitable `ρ`-Latin square extending `M`).

## Source correspondence

Corresponds to Lemma 2.2 (`arXiv_Embedding_Equitable_Rectangles.tex:487-589`) and lines
257–260 (Nash-Williams' lemma) of `arXiv:2606.26335`. The lower bounds `min 1 (n - r)` and
`min 1 (n - s)` cover the boundary cases `r = n` and `s = n`, and the inductive step preserves the
normalized bound of equation (5) (`approxEq_split_rem`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

section MultiTranspose

/-- Transpose of a multi-array `P : Fin r → Fin s → Multiset (Fin k)`. -/
def multiTranspose {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) :
    Fin s → Fin r → Multiset (Fin k) :=
  fun j i ↦ P i j

lemma multiTranspose_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) :
    multiTranspose P = fun j i ↦ P i j := (rfl)

@[simp]
lemma multiTranspose_apply {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (j : Fin s) (i : Fin r) : multiTranspose P j i = P i j := (rfl)

@[simp]
lemma multiTranspose_transpose {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) :
    multiTranspose (multiTranspose P) = P := by
  funext i j
  simp [multiTranspose_apply]

@[simp]
theorem multiRowCount_multiTranspose {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (j : Fin s) (ℓ : Fin k) :
    multiRowCount (multiTranspose P) j ℓ = multiColCount P j ℓ := by
  rw [multiRowCount_def, multiColCount_def]
  rfl

@[simp]
theorem multiColCount_multiTranspose {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i : Fin r) (ℓ : Fin k) :
    multiColCount (multiTranspose P) i ℓ = multiRowCount P i ℓ := by
  rw [multiColCount_def, multiRowCount_def]
  rfl

@[simp]
theorem multiTotalCount_multiTranspose {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (ℓ : Fin k) :
    multiTotalCount (multiTranspose P) ℓ = multiTotalCount P ℓ := by
  rw [multiTotalCount_def, multiTotalCount_def, Finset.sum_comm]
  rfl

@[simp]
theorem multiCellCard_multiTranspose {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (j : Fin s) (i : Fin r) :
    multiCellCard (multiTranspose P) j i = multiCellCard P i j := by
  rw [multiCellCard_def, multiCellCard_def]
  rfl

theorem multiExtendsRect_multiTranspose_iff {r s r' s' k : ℕ} {hr : r ≤ r'} {hs : s ≤ s'}
    {M : Fin r → Fin s → Fin k} {P : Fin r' → Fin s' → Multiset (Fin k)} :
    MultiExtendsRect hs hr (arrayTranspose M) (multiTranspose P) ↔
      MultiExtendsRect hr hs M P := by
  simp only [multiExtendsRect_iff, multiTranspose_apply, arrayTranspose_apply]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

private lemma multiColWeight_eq_multiRowWeight (n a b : ℕ) (i : Fin (a + b)) :
    multiColWeight n a b i = multiRowWeight n a b i := by
  rw [multiColWeight_def, multiRowWeight_def]

theorem isValidMultiCompletion_multiTranspose_iff {r s v w k : ℕ} {hr : r ≤ r + v}
    {hs : s ≤ s + w} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {P : Fin (r + v) → Fin (s + w) → Multiset (Fin k)} :
    IsValidMultiCompletion hs hr n ρ (arrayTranspose M) (multiTranspose P) ↔
      IsValidMultiCompletion hr hs n ρ M P := by
  simp only [isValidMultiCompletion_iff, multiExtendsRect_multiTranspose_iff,
    multiTotalCount_multiTranspose, multiCellCard_multiTranspose, multiRowCount_multiTranspose,
    multiColCount_multiTranspose, multiColWeight_eq_multiRowWeight]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun i j ↦ ?_, h5, h4⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun j i ↦ ?_, h5, h4⟩⟩
  · rw [h3 j i, mul_comm]
  · rw [h3 i j, mul_comm]

end MultiTranspose

section SplitArithmetic

private lemma approxEq_split_head {P x m a n : ℕ}
    (hP : FloorRing.ApproxEq ((P : ℚ) / m) ((a : ℚ) / n))
    (hx : ⌊(P : ℚ) / m⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ ⌈(P : ℚ) / m⌉) :
    FloorRing.ApproxEq ((x : ℚ) / 1) ((a : ℚ) / n) := by
  rw [div_one]
  exact FloorRing.ApproxEq.trans ((FloorRing.intCast_approxEq_iff (x : ℤ) ((P : ℚ) / m)).mpr hx) hP

private lemma approxEq_split_rem {P x m a n : ℕ} (hm : 0 < m)
    (hP : FloorRing.ApproxEq ((P : ℚ) / (m + 1 : ℕ)) ((a : ℚ) / n))
    (hx : ⌊(P : ℚ) / (m + 1 : ℕ)⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ ⌈(P : ℚ) / (m + 1 : ℕ)⌉) :
    x ≤ P ∧ FloorRing.ApproxEq (((P - x : ℕ) : ℚ) / m) ((a : ℚ) / n) := by
  have hm1_pos : 0 < m + 1 := Nat.succ_pos m
  have hm1Q : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr hm1_pos
  have hx_le_P : x ≤ P := by
    have hdiv : (P : ℚ) / (m + 1 : ℕ) ≤ (P : ℚ) :=
      div_le_self (Nat.cast_nonneg P) (by exact_mod_cast hm1_pos)
    have hceil : ⌈(P : ℚ) / (m + 1 : ℕ)⌉ ≤ (P : ℤ) :=
      Int.ceil_le.mpr (by exact_mod_cast hdiv)
    omega
  refine ⟨hx_le_P, ?_⟩
  rw [approxEq_div_nat_iff hm (P - x)]
  rw [approxEq_div_nat_iff hm1_pos P] at hP
  rcases hP with ⟨hPlo, hPhi⟩
  rcases hx with ⟨hxlo, hxhi⟩
  have hcast : ((P - x : ℕ) : ℤ) = (P : ℤ) - x := by omega
  rw [hcast]
  have hceil_bound : ⌈(P : ℚ) / (m + 1 : ℕ)⌉ ≤ (P : ℤ) - (m : ℤ) * ⌊(a : ℚ) / n⌋ := by
    rw [Int.ceil_le, div_le_iff₀ hm1Q]
    have hmul : (P : ℤ) ≤ ((P : ℤ) - (m : ℤ) * ⌊(a : ℚ) / n⌋) * ((m + 1 : ℕ) : ℤ) := by
      have h1 : (((m + 1 : ℕ) : ℤ) * ⌊(a : ℚ) / n⌋) ≤ P := hPlo
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast hmul
  have hfloor_bound : (P : ℤ) - (m : ℤ) * ⌈(a : ℚ) / n⌉ ≤ ⌊(P : ℚ) / (m + 1 : ℕ)⌋ := by
    rw [Int.le_floor, le_div_iff₀ hm1Q]
    have hmul : ((P : ℤ) - (m : ℤ) * ⌈(a : ℚ) / n⌉) * ((m + 1 : ℕ) : ℤ) ≤ P := by
      have h1 : (P : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * ⌈(a : ℚ) / n⌉ := hPhi
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast hmul
  exact ⟨by omega, by omega⟩

private lemma multiset_count_map_finset {α β : Type*} [DecidableEq β]
    (F : Finset α) (f : α → β) (b : β) :
    (F.val.map f).count b = (F.filter fun a ↦ f a = b).card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons, ih,
      Finset.filter_insert]
    by_cases hfa : f a = b
    · have hna : a ∉ s.filter (fun x ↦ f x = b) := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfa h), Finset.card_insert_of_notMem hna,
        ite_eq_left_iff.mpr (fun h ↦ absurd hfa.symm h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfa),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hfa), add_zero]

private lemma card_finset_partition_fst {ι κ γ : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (ι × κ × γ)) :
    F.card = ∑ i : ι, (F.filter fun p ↦ p.1 = i).card := by
  simpa only [Finset.card_filter] using
    Finset.card_eq_sum_card_fiberwise (f := fun p : ι × κ × γ ↦ p.1)
      (s := F) (t := (Finset.univ : Finset ι)) (fun _ _ ↦ Finset.mem_univ _)

private lemma card_finset_partition_snd {ι κ γ : Type*} [Fintype κ] [DecidableEq κ]
    (F : Finset (ι × κ × γ)) :
    F.card = ∑ l : κ, (F.filter fun p ↦ p.2.1 = l).card := by
  simpa only [Finset.card_filter] using
    Finset.card_eq_sum_card_fiberwise (f := fun p : ι × κ × γ ↦ p.2.1)
      (s := F) (t := (Finset.univ : Finset κ)) (fun _ _ ↦ Finset.mem_univ _)

end SplitArithmetic

section RowSplitting

private theorem claim2_step_row {r s v w k n : ℕ} (hv : 1 ≤ v) (hv_lt : r + v < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {P : Fin (r + v) → Fin (s + w) → Multiset (Fin k)}
    (hP : IsValidMultiCompletion (Nat.le_add_right r v) (Nat.le_add_right s w) n ρ M P) :
    ∃ Q : Fin (r + (v + 1)) → Fin (s + w) → Multiset (Fin k),
      IsValidMultiCompletion (Nat.le_add_right r (v + 1)) (Nat.le_add_right s w) n ρ M Q := by
  classical
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := isValidMultiCompletion_iff.mp hP
  let hrv_pos : 0 < r + v := by omega
  let lastIdx : Fin (r + v) := ⟨r + v - 1, Nat.sub_lt hrv_pos Nat.one_pos⟩
  let m : ℕ := n - (r + v)
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm1 : m + 1 = n - r - v + 1 := by dsimp [m]; omega
  have hw_last : multiRowWeight n r v lastIdx = m + 1 := by
    dsimp [lastIdx]
    rw [multiRowWeight_last hrv_pos, hm1]
  let mkElem : Fin (s + w) → Fin k → ℕ → Fin (s + w) × Fin k × ℕ := fun j ℓ t ↦ (j, ℓ, t)
  let mkEmbed : ∀ (j : Fin (s + w)) (ℓ : Fin k), ℕ ↪ Fin (s + w) × Fin k × ℕ := fun j ℓ ↦
    ⟨mkElem j ℓ, fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  let S : Finset (Fin (s + w) × Fin k × ℕ) :=
    (Finset.univ : Finset (Fin (s + w))).biUnion fun j ↦
      (Finset.univ : Finset (Fin k)).biUnion fun ℓ ↦
        (Finset.range ((P lastIdx j).count ℓ)).map (mkEmbed j ℓ)
  let P_sym : Fin k → Finset (Fin (s + w) × Fin k × ℕ) := fun ℓ ↦ S.filter fun p ↦ p.2.1 = ℓ
  let P_col : Fin (s + w) → Finset (Fin (s + w) × Fin k × ℕ) := fun j ↦ S.filter fun p ↦ p.1 = j
  let 𝒜 : Finset (Finset (Fin (s + w) × Fin k × ℕ)) := Finset.univ.image P_sym
  let ℬ : Finset (Finset (Fin (s + w) × Fin k × ℕ)) := Finset.univ.image P_col
  have h𝒜 : 𝒜.IsLaminar := by
    rw [Finset.isLaminar_iff]
    intro A hA B hB hAB
    obtain ⟨ℓ₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ℓ₂, _, rfl⟩ := Finset.mem_image.mp hB
    refine Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_)
    rw [Finset.mem_filter] at hp1 hp2
    exact hAB (congrArg P_sym (hp1.2.symm.trans hp2.2))
  have hℬ : ℬ.IsLaminar := by
    rw [Finset.isLaminar_iff]
    intro A hA B hB hAB
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hB
    refine Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_)
    rw [Finset.mem_filter] at hp1 hp2
    exact hAB (congrArg P_col (hp1.2.symm.trans hp2.2))
  have h𝒜S : ∀ W ∈ 𝒜, W ⊆ S := by
    intro W hW
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hW
    exact Finset.filter_subset _ _
  have hℬS : ∀ W ∈ ℬ, W ⊆ S := by
    intro W hW
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hW
    exact Finset.filter_subset _ _
  obtain ⟨U, hUS, hUW⟩ :=
    Finset.exists_subset_floor_le_card_inter_le_ceil h𝒜 hℬ h𝒜S hℬS (Nat.succ_pos m)
  have hcard_cell : ∀ (j : Fin (s + w)) (ℓ : Fin k),
      ((S.filter fun p ↦ p.1 = j ∧ p.2.1 = ℓ)).card = (P lastIdx j).count ℓ := by
    intro j ℓ
    have heq : S.filter (fun p ↦ p.1 = j ∧ p.2.1 = ℓ) =
        (Finset.range ((P lastIdx j).count ℓ)).map (mkEmbed j ℓ) := by
      ext ⟨j', ℓ', t'⟩
      simp only [S, mkEmbed, mkElem, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨⟨j₀, ℓ₀, t₀, ht₀, h⟩, rfl, rfl⟩
        obtain ⟨rfl, h''⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h''
        exact ⟨t₀, ht₀, rfl⟩
      · rintro ⟨t₀, ht₀, h⟩
        obtain ⟨rfl, h''⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h''
        exact ⟨⟨j, ℓ, t₀, ht₀, rfl⟩, rfl, rfl⟩
    rw [heq, Finset.card_map, Finset.card_range]
  have hcard_sym : ∀ ℓ : Fin k, (P_sym ℓ).card = multiRowCount P lastIdx ℓ := by
    intro ℓ
    rw [card_finset_partition_fst, multiRowCount_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.filter_filter]
    simpa only [and_comm] using hcard_cell j ℓ
  have hcard_col : ∀ j : Fin (s + w), (P_col j).card = multiCellCard P lastIdx j := by
    intro j
    rw [card_finset_partition_snd, multiCellCard_def]
    have hsum : (P lastIdx j).card = ∑ ℓ : Fin k, (P lastIdx j).count ℓ := by
      clear hUW hP1 hP2 hP3 hP4 hP5
      induction (P lastIdx j) using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        simp only [Multiset.card_cons, Multiset.count_cons, Finset.sum_add_distrib, ih,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.filter_filter]
    exact hcard_cell j ℓ
  have hU_col : ∀ j : Fin (s + w), (U ∩ P_col j).card = multiColWeight n s w j := by
    intro j
    have hu := hUW (P_col j)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [hcard_col j, hP3 lastIdx j, hw_last] at hu
    have hdiv : (((m + 1) * multiColWeight n s w j : ℕ) : ℚ) / (m.succ : ℕ) =
        ((multiColWeight n s w j : ℤ) : ℚ) := by
      push_cast
      rw [mul_div_cancel_left₀ _ (by positivity)]
    rw [hdiv, Int.floor_intCast, Int.ceil_intCast] at hu
    omega
  let upperCell : Fin (s + w) → Multiset (Fin k) := fun j ↦
    (U ∩ P_col j).val.map (fun p ↦ p.2.1)
  have hupper_card : ∀ j : Fin (s + w), (upperCell j).card = (U ∩ P_col j).card := by
    intro j
    simp [upperCell, Finset.card_def]
  have hupper_count : ∀ (j : Fin (s + w)) (ℓ : Fin k),
      (upperCell j).count ℓ = ((U ∩ P_col j).filter fun p ↦ p.2.1 = ℓ).card :=
    fun j ℓ ↦ multiset_count_map_finset (U ∩ P_col j) (fun p ↦ p.2.1) ℓ
  have hupper_le : ∀ j : Fin (s + w), upperCell j ≤ P lastIdx j := by
    intro j
    rw [Multiset.le_iff_count]
    intro ℓ
    rw [hupper_count j ℓ, ← hcard_cell j ℓ]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_inter, P_col] at hp ⊢
    exact ⟨hp.1.2.1, hp.1.2.2, hp.2⟩
  let lowerCell : Fin (s + w) → Multiset (Fin k) := fun j ↦ P lastIdx j - upperCell j
  have hadd_cell : ∀ j : Fin (s + w), upperCell j + lowerCell j = P lastIdx j :=
    fun j ↦ add_tsub_cancel_of_le (hupper_le j)
  have hsum_sym : ∀ ℓ : Fin k,
      ∑ j : Fin (s + w), (upperCell j).count ℓ = (U ∩ P_sym ℓ).card := by
    intro ℓ
    rw [card_finset_partition_fst]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hupper_count j ℓ]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter, P_sym, P_col]
    tauto
  let penQIdx : Fin (r + (v + 1)) := ⟨r + v - 1, by omega⟩
  let lastQIdx : Fin (r + (v + 1)) := ⟨r + v, by omega⟩
  let Q : Fin (r + (v + 1)) → Fin (s + w) → Multiset (Fin k) := fun i j ↦
    if hi : i.1 + 1 < r + v then P ⟨i.1, by omega⟩ j
    else if hi2 : i.1 + 1 = r + v then upperCell j
    else lowerCell j
  have hQ_lt : ∀ {i : Fin (r + (v + 1))} (hi : i.1 + 1 < r + v) (j : Fin (s + w)),
      Q i j = P ⟨i.1, by omega⟩ j := fun hi j ↦ by simp [Q, hi]
  have hQ_pen : ∀ j : Fin (s + w), Q penQIdx j = upperCell j := fun j ↦ by
    have h2 : penQIdx.1 + 1 = r + v := by dsimp [penQIdx]; omega
    simp [Q, h2]
  have hQ_last : ∀ j : Fin (s + w), Q lastQIdx j = lowerCell j := fun j ↦ by
    have h1 : ¬ (lastQIdx.1 + 1 < r + v) := by dsimp [lastQIdx]; omega
    have h2 : ¬ (lastQIdx.1 + 1 = r + v) := by dsimp [lastQIdx]; omega
    simp [Q, h1, h2]
  have hsum_rows : ∀ (j : Fin (s + w)) (f : Multiset (Fin k) → ℕ),
      (∀ x y, f (x + y) = f x + f y) →
      ∑ i : Fin (r + (v + 1)), f (Q i j) = ∑ i : Fin (r + v), f (P i j) := by
    intro j f hf
    have hpen_val : penQIdx.1 = r + v - 1 := rfl
    have hlast_val : lastQIdx.1 = r + v := rfl
    have hlastIdx_val : lastIdx.1 = r + v - 1 := rfl
    have hsplitQ : ∑ i : Fin (r + (v + 1)), f (Q i j) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (r + (v + 1)) ↦ i.1 + 1 < r + v), f (Q i j)) +
          (f (Q penQIdx j) + f (Q lastQIdx j)) := by
      have h1 : Finset.univ =
          (Finset.univ.filter fun i : Fin (r + (v + 1)) ↦ i.1 + 1 < r + v) ∪
            {penQIdx, lastQIdx} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h : i.1 + 1 < r + v
        · exact Or.inl h
        · right
          have hi := i.2
          by_cases h2 : i.1 + 1 = r + v
          · exact Or.inl (Fin.ext (by rw [hpen_val]; omega))
          · exact Or.inr (Fin.ext (by rw [hlast_val]; omega))
      have hd1 : Disjoint (Finset.univ.filter fun i : Fin (r + (v + 1)) ↦ i.1 + 1 < r + v)
          {penQIdx, lastQIdx} := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff] at hi1 hi2
        rw [hpen_val, hlast_val] at hi2
        omega
      have hd2 : penQIdx ≠ lastQIdx := by
        intro h
        have hv : penQIdx.1 = lastQIdx.1 := congrArg Fin.val h
        rw [hpen_val, hlast_val] at hv
        omega
      conv_lhs => rw [h1, Finset.sum_union hd1, Finset.sum_pair hd2]
    have hsplitP : ∑ i : Fin (r + v), f (P i j) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (r + v) ↦ i.1 + 1 < r + v), f (P i j)) +
          f (P lastIdx j) := by
      have h1 : Finset.univ =
          (Finset.univ.filter fun i : Fin (r + v) ↦ i.1 + 1 < r + v) ∪ {lastIdx} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_singleton, true_iff]
        by_cases h : i.1 + 1 < r + v
        · exact Or.inl h
        · have hi := i.2
          exact Or.inr (Fin.ext (by rw [hlastIdx_val]; omega))
      have hd1 : Disjoint (Finset.univ.filter fun i : Fin (r + v) ↦ i.1 + 1 < r + v) {lastIdx} := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hi1 hi2
        rw [hlastIdx_val] at hi2
        omega
      conv_lhs => rw [h1, Finset.sum_union hd1, Finset.sum_singleton]
    rw [hsplitQ, hsplitP, hQ_pen j, hQ_last j, ← hf, hadd_cell j]
    congr 1
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by rw [Finset.mem_filter] at hi; omega⟩)
      ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [hQ_lt hi.2 j]
  have hwQ_pen : multiRowWeight n r (v + 1) penQIdx = 1 :=
    multiRowWeight_of_lt (by dsimp [penQIdx]; omega)
  have hwQ_last : multiRowWeight n r (v + 1) lastQIdx = m := by
    rw [multiRowWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [lastQIdx]; omega) h)]
    dsimp [m]; omega
  refine ⟨Q, isValidMultiCompletion_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [multiExtendsRect_iff]
    intro i j
    have hi : (Fin.castLE (Nat.le_add_right r (v + 1)) i).1 + 1 < r + v := by
      simp only [Fin.val_castLE]
      omega
    rw [hQ_lt hi (Fin.castLE (Nat.le_add_right s w) j)]
    exact multiExtendsRect_iff.mp hP1 i j
  · intro ℓ
    rw [multiTotalCount_eq_sum_multiColCount, ← hP2 ℓ, multiTotalCount_eq_sum_multiColCount]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [multiColCount_def, multiColCount_def]
    exact hsum_rows j (fun s ↦ Multiset.count ℓ s) (fun x y ↦ Multiset.count_add ℓ x y)
  · intro i j
    rw [multiCellCard_def]
    by_cases hi : i.1 + 1 < r + v
    · rw [hQ_lt hi j]
      have hcardP := hP3 ⟨i.1, Nat.lt_of_succ_lt hi⟩ j
      rw [multiCellCard_def, multiRowWeight_of_lt hi] at hcardP
      rw [multiRowWeight_of_lt (Nat.lt_succ_of_lt hi)]
      exact hcardP
    · by_cases hi2 : i.1 + 1 = r + v
      · have hieq : i = penQIdx := Fin.ext (by dsimp [penQIdx]; omega)
        subst hieq
        rw [hQ_pen j, hupper_card j, hU_col j, hwQ_pen, one_mul]
      · have hieq : i = lastQIdx := Fin.ext (by dsimp [lastQIdx]; omega)
        subst hieq
        rw [hQ_last j]
        dsimp only [lowerCell]
        rw [Multiset.card_sub (hupper_le j), hupper_card j, hU_col j]
        have hp_card : (P lastIdx j).card = (m + 1) * multiColWeight n s w j := by
          simpa [multiCellCard_def, hw_last] using hP3 lastIdx j
        rw [hwQ_last, hp_card, Nat.succ_mul, Nat.add_sub_cancel]
  · intro i ℓ
    by_cases hi : i.1 + 1 < r + v
    · have hrow : multiRowCount Q i ℓ = multiRowCount P ⟨i.1, Nat.lt_of_succ_lt hi⟩ ℓ := by
        rw [multiRowCount_def, multiRowCount_def]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ_lt hi j]
      have hp4 := hP4 ⟨i.1, Nat.lt_of_succ_lt hi⟩ ℓ
      rw [multiRowWeight_of_lt hi] at hp4
      rw [hrow, multiRowWeight_of_lt (Nat.lt_succ_of_lt hi)]
      exact hp4
    · have hP_last := hP4 lastIdx ℓ
      rw [hw_last] at hP_last
      have hu := hUW (P_sym ℓ)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)))
      rw [hcard_sym ℓ] at hu
      by_cases hi2 : i.1 + 1 = r + v
      · have hieq : i = penQIdx := Fin.ext (by dsimp [penQIdx]; omega)
        subst hieq
        have hrow : multiRowCount Q penQIdx ℓ = (U ∩ P_sym ℓ).card := by
          rw [multiRowCount_def, ← hsum_sym ℓ]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ_pen j]
        rw [hrow, hwQ_pen, Nat.cast_one]
        exact approxEq_split_head hP_last hu
      · have hieq : i = lastQIdx := Fin.ext (by dsimp [lastQIdx]; omega)
        subst hieq
        have hrem := approxEq_split_rem hm_pos hP_last hu
        have hrow : multiRowCount Q lastQIdx ℓ =
            multiRowCount P lastIdx ℓ - (U ∩ P_sym ℓ).card := by
          rw [multiRowCount_def, multiRowCount_def, ← hsum_sym ℓ, ← Finset.sum_tsub_distrib]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hQ_last j, Multiset.count_sub]
          · intro j _; exact Multiset.le_iff_count.mp (hupper_le j) ℓ
        rw [hrow, hwQ_last]
        exact hrem.2
  · intro j ℓ
    have hcol : multiColCount Q j ℓ = multiColCount P j ℓ := by
      rw [multiColCount_def, multiColCount_def]
      exact hsum_rows j (fun s ↦ Multiset.count ℓ s) (fun x y ↦ Multiset.count_add ℓ x y)
    rw [hcol]
    exact hP5 j ℓ

private theorem claim2_step_col {r s v w k n : ℕ} (hw : 1 ≤ w) (hw_lt : s + w < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {P : Fin (r + v) → Fin (s + w) → Multiset (Fin k)}
    (hP : IsValidMultiCompletion (Nat.le_add_right r v) (Nat.le_add_right s w) n ρ M P) :
    ∃ Q : Fin (r + v) → Fin (s + (w + 1)) → Multiset (Fin k),
      IsValidMultiCompletion (Nat.le_add_right r v) (Nat.le_add_right s (w + 1)) n ρ M Q := by
  have hPT : IsValidMultiCompletion (Nat.le_add_right s w) (Nat.le_add_right r v) n ρ
      (arrayTranspose M) (multiTranspose P) :=
    isValidMultiCompletion_multiTranspose_iff.mpr hP
  obtain ⟨QT, hQT⟩ := claim2_step_row hw hw_lt hPT
  refine ⟨multiTranspose QT, ?_⟩
  exact (isValidMultiCompletion_multiTranspose_iff
    (hr := Nat.le_add_right r v) (hs := Nat.le_add_right s (w + 1))
    (M := M) (P := multiTranspose QT)).mp
    (by simpa only [arrayTranspose_transpose, multiTranspose_transpose] using hQT)

end RowSplitting

section Claim2Theorem

/-- **Inductive multi-array splitting (Lemma 2.2)**
(`arXiv_Embedding_Equitable_Rectangles.tex:487-589`): given a valid initial multi-array completion
`T` at `(v₀, w₀) = (min 1 (n - r), min 1 (n - s))`, there exists a valid `(r + v) × (s + w)`
multi-array completion `P` for every `min 1 (n - r) ≤ v ≤ n - r` and `min 1 (n - s) ≤ w ≤ n - s`.
Notice this works for all `0 ≤ r, s ≤ n` (including `r = s = 0`). -/
theorem claim2_of_base {r s k n : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {T : Fin (r + min 1 (n - r)) → Fin (s + min 1 (n - s)) → Multiset (Fin k)}
    (hT : IsValidMultiCompletion (Nat.le_add_right r (min 1 (n - r)))
      (Nat.le_add_right s (min 1 (n - s))) n ρ M T)
    {v w : ℕ} (hv0 : min 1 (n - r) ≤ v) (hv : v ≤ n - r)
    (hw0 : min 1 (n - s) ≤ w) (hw : w ≤ n - s) :
    ∃ P : Fin (r + v) → Fin (s + w) → Multiset (Fin k),
      IsValidMultiCompletion (Nat.le_add_right r v) (Nat.le_add_right s w) n ρ M P := by
  have hrow : ∀ v', min 1 (n - r) ≤ v' → v' ≤ n - r →
      ∃ P : Fin (r + v') → Fin (s + min 1 (n - s)) → Multiset (Fin k),
        IsValidMultiCompletion (Nat.le_add_right r v')
          (Nat.le_add_right s (min 1 (n - s))) n ρ M P := by
    intro v' hv'_lo hv'_hi
    induction v', hv'_lo using Nat.le_induction with
    | base => exact ⟨T, hT⟩
    | succ v'' hv''_lo ih =>
      obtain ⟨P'', hP''⟩ := ih (Nat.le_of_succ_le hv'_hi)
      have hv''_1 : 1 ≤ v'' := by omega
      have hv''_lt : r + v'' < n := by omega
      exact claim2_step_row hv''_1 hv''_lt hP''
  obtain ⟨P₀, hP₀⟩ := hrow v hv0 hv
  have hcol : ∀ w', min 1 (n - s) ≤ w' → w' ≤ n - s →
      ∃ P : Fin (r + v) → Fin (s + w') → Multiset (Fin k),
        IsValidMultiCompletion (Nat.le_add_right r v) (Nat.le_add_right s w') n ρ M P := by
    intro w' hw'_lo hw'_hi
    induction w', hw'_lo using Nat.le_induction with
    | base => exact ⟨P₀, hP₀⟩
    | succ w'' hw''_lo ih =>
      obtain ⟨P'', hP''⟩ := ih (Nat.le_of_succ_le hw'_hi)
      have hw''_1 : 1 ≤ w'' := by omega
      have hw''_lt : s + w'' < n := by omega
      exact claim2_step_col hw''_1 hw''_lt hP''
  exact hcol w hw0 hw

/-- Full `n × n` completion extraction from a valid initial multi-array completion `T` via `claim2`
with `v = n - r` and `w = n - s`. -/
theorem exists_square_of_valid_initial_multiCompletion {r s k n : ℕ} (hn : 0 < n)
    (hr : r ≤ n) (hs : s ≤ n) {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {T : Fin (r + min 1 (n - r)) → Fin (s + min 1 (n - s)) → Multiset (Fin k)}
    (hT : IsValidMultiCompletion (Nat.le_add_right r (min 1 (n - r)))
      (Nat.le_add_right s (min 1 (n - s))) n ρ M T) :
    ∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hr hs M N ∧ IsEquitableRhoLatinSquare n ρ N := by
  obtain ⟨P, hP⟩ := claim2_of_base hr hs hT (Nat.min_le_right 1 (n - r)) le_rfl
    (Nat.min_le_right 1 (n - s)) le_rfl
  obtain ⟨N, hExt, hSq⟩ := hP.exists_square hn (Nat.add_sub_of_le hr) (Nat.add_sub_of_le hs)
  exact ⟨N, hExt, hSq⟩

end Claim2Theorem

end Papers.arxiv_2606_26335
