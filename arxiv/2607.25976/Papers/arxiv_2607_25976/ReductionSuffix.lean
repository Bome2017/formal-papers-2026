module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map of
   a symplectic column by decreasing the rank by one", arXiv:2607.25976,
   https://arxiv.org/abs/2607.25976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ReductionComposition

/-!
# Suffix-Interval Decomposition and Reduction Helpers

This module establishes the core structural suffix-interval lemmas for Watanabe's symplectic
column reduction (`SymplecticTableau.redFinset`) and combinatorial $R$-matrix
(`SymplecticTableau.columnRMatrixFinset`) needed to prove surjectivity and the inverse reduction
recursion in `arXiv:2607.25976`:

1. **Complement-interval combinatorial $R$-matrix identities**: unified action of
   `columnRMatrixFinset` on a prefix set with a contiguous suffix interval paired against a
   single-element complement, together with its inverse and reduction step under suffix replacement.
2. **Suffix-interval decomposition**: every nonempty reduced column `B' = redFinset a` yields a
   decomposition `a = a.filter (· < L) ∪ Ico L (L + s)` with `Even L`, `Even s`, and sharp
   cardinality and upper-bound invariants.
3. **Parity-fixed suffix characterization and maximal suffix removal**: characterization of
   symplectic columns having a parity-fixed suffix interval, existence and uniqueness of the
   maximal suffix length, and symplecticity and reduction behavior of the rank-reduced column.
-/

public section

namespace Papers.arxiv_2607_25976

open Finset
open SymplecticTableau
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

/-! ### Part 1: Complement-interval combinatorial $R$-matrix identities -/

private theorem subset_eq_filter_union_Icc {A : Finset ℕ} {x R_end : ℕ}
    (hA : A ⊆ range (R_end + 1)) (hIcc : Icc x R_end ⊆ A) :
    A = A.filter (· < x) ∪ Icc x R_end := by
  ext z
  simp only [mem_union, mem_filter, mem_Icc]
  constructor
  · intro hz
    have hzR : z ≤ R_end := Nat.lt_succ_iff.mp (mem_range.mp (hA hz))
    by_cases hzx : z < x
    · exact Or.inl ⟨hz, hzx⟩
    · exact Or.inr ⟨le_of_not_gt hzx, hzR⟩
  · rintro (⟨hz, _⟩ | hzI)
    · exact hz
    · exact hIcc (mem_Icc.mpr hzI)

/-- Rewrites `(A.erase x) ∪ {R_end + 1}` as `(A.filter (· < x)) ∪ Icc (x + 1) (R_end + 1)`
whenever `A ⊆ Finset.range (R_end + 1)`, `x ≤ R_end`, and `Icc x R_end ⊆ A`. -/
theorem erase_union_singleton_eq_filter_union_Icc {A : Finset ℕ} {x R_end : ℕ}
    (hA : A ⊆ range (R_end + 1)) (hx : x ≤ R_end) (hIcc : Icc x R_end ⊆ A) :
    (A.erase x) ∪ {R_end + 1} = A.filter (· < x) ∪ Icc (x + 1) (R_end + 1) := by
  ext z
  simp only [mem_union, mem_erase, mem_singleton, mem_filter, mem_Icc]
  constructor
  · rintro (⟨hzx, hzA⟩ | rfl)
    · have hzR : z ≤ R_end := Nat.lt_succ_iff.mp (mem_range.mp (hA hzA))
      rcases lt_or_gt_of_ne hzx with hlt | hgt
      · exact Or.inl ⟨hzA, hlt⟩
      · exact Or.inr ⟨hgt, by omega⟩
    · exact Or.inr ⟨by omega, le_rfl⟩
  · rintro (⟨hzA, hzx⟩ | ⟨hxz, hzR⟩)
    · exact Or.inl ⟨hzx.ne, hzA⟩
    · rcases eq_or_lt_of_le hzR with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨by omega, hIcc (mem_Icc.mpr ⟨by omega, by omega⟩)⟩

/-- Rewrites `(A.erase x) ∪ {R_end + 1, R_end + 2}` as `A.filter (· < x) ∪ Icc (x + 1) (R_end + 2)`
whenever `A ⊆ Finset.range (R_end + 1)`, `x ≤ R_end`, and `Icc x R_end ⊆ A`. -/
theorem erase_union_pair_eq_filter_union_Icc {A : Finset ℕ} {x R_end : ℕ}
    (hA : A ⊆ range (R_end + 1)) (hx : x ≤ R_end) (hIcc : Icc x R_end ⊆ A) :
    (A.erase x) ∪ {R_end + 1, R_end + 2} = A.filter (· < x) ∪ Icc (x + 1) (R_end + 2) := by
  ext z
  simp only [mem_union, mem_erase, mem_insert, mem_singleton, mem_filter, mem_Icc]
  constructor
  · rintro (⟨hzx, hzA⟩ | rfl | rfl)
    · have hzR : z ≤ R_end := Nat.lt_succ_iff.mp (mem_range.mp (hA hzA))
      rcases lt_or_gt_of_ne hzx with hlt | hgt
      · exact Or.inl ⟨hzA, hlt⟩
      · exact Or.inr ⟨hgt, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, le_rfl⟩
  · rintro (⟨hzA, hzx⟩ | ⟨hxz, hzR⟩)
    · exact Or.inl ⟨hzx.ne, hzA⟩
    · by_cases h1 : z = R_end + 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : z = R_end + 2
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨by omega, hIcc (mem_Icc.mpr ⟨by omega, by omega⟩)⟩

/-- Cardinality of `(A.erase x) ∪ {R_end + 1, R_end + 2}` when `A ⊆ Finset.range (R_end + 1)`
and `x ∈ A`. -/
theorem card_erase_union_pair {A : Finset ℕ} {x R_end : ℕ}
    (hA : A ⊆ range (R_end + 1)) (hx : x ∈ A) :
    ((A.erase x) ∪ {R_end + 1, R_end + 2}).card = A.card + 1 := by
  have hdisj : Disjoint (A.erase x) {R_end + 1, R_end + 2} := disjoint_left.mpr fun z hz hp ↦ by
    have hzR : z < R_end + 1 := mem_range.mp (hA (mem_of_mem_erase hz))
    simp only [mem_insert, mem_singleton] at hp
    omega
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hx, card_pair (by omega)]
  have hxpos : 1 ≤ A.card := card_pos.mpr ⟨x, hx⟩
  omega

/-- Unified complement-interval $R$-matrix identity (forward direction): for `A ⊆ range (R_end + 1)`
with `x ≤ R_end`, `R_end + 1 < m`, and `Icc x R_end ⊆ A`, applying `columnRMatrixFinset` to
`(A, (range m).erase x)` shifts the interval up by `1` and moves the complement index to
`R_end + 1`. -/
theorem columnRMatrixFinset_complement_interval {m x R_end : ℕ} {A : Finset ℕ}
    (hA : A ⊆ range (R_end + 1)) (hx : x ≤ R_end) (hRm : R_end + 1 < m)
    (hIcc : Icc x R_end ⊆ A) :
    columnRMatrixFinset A ((range m).erase x) =
      ((range m).erase (R_end + 1), (A.erase x) ∪ {R_end + 1}) := by
  have hu : A.filter (· < x) ⊆ range x := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
  have hcam := columnRMatrixFinset_camel_inv (m := m) (r := x + 1) (s := R_end + 1)
    (Nat.succ_pos x) (by omega) hRm hu
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← subset_eq_filter_union_Icc hA hIcc,
    ← erase_union_singleton_eq_filter_union_Icc hA hx hIcc] at hcam
  exact hcam

/-- Unified complement-interval $R$-matrix identity (inverse direction): applying
`columnRMatrixFinset` to `((range m).erase (R_end + 1), (A.erase x) ∪ {R_end + 1})` recovers
`(A, (range m).erase x)`. -/
theorem columnRMatrixFinset_complement_interval_inv {m x R_end : ℕ} {A : Finset ℕ}
    (hA : A ⊆ range (R_end + 1)) (hx : x ≤ R_end) (hRm : R_end + 1 < m)
    (hIcc : Icc x R_end ⊆ A) :
    columnRMatrixFinset ((range m).erase (R_end + 1)) ((A.erase x) ∪ {R_end + 1}) =
      (A, (range m).erase x) := by
  have hinv := columnRMatrixFinset_involutive A ((range m).erase x)
  rwa [columnRMatrixFinset_complement_interval hA hx hRm hIcc] at hinv

/-- Replacing `x` by `{R_end + 1, R_end + 2}` in a set `A` with suffix `Icc x R_end` (where
`Even (R_end + 1)`) inserts `paritySwap x` into `redFinset A` whenever `redFinset A ⊆ range x`. -/
theorem redFinset_erase_union_pair_of_red_subset {A : Finset ℕ} {x R_end : ℕ}
    (hA : A ⊆ range (R_end + 1)) (hx : x ≤ R_end) (hIcc : Icc x R_end ⊆ A)
    (hRe : Even (R_end + 1)) (hred : redFinset A ⊆ range x) :
    redFinset ((A.erase x) ∪ {R_end + 1, R_end + 2}) = insert (paritySwap x) (redFinset A) := by
  set u := A.filter (· < x)
  set d := (redFinset u).card + u.card
  have hu : u ⊆ range x := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
  have hu1 : u ⊆ range (x + 1) := hu.trans (range_mono (Nat.le_succ x))
  have hu_red : redFinset u ⊆ range x := (redFinset_subset u).trans hu
  have hR_odd : ¬ Even R_end := by rw [Nat.even_iff] at hRe ⊢; omega
  have hR2_odd : ¬ Even (R_end + 2) := by rw [Nat.even_iff] at hRe ⊢; omega
  have hA_eq : A = u ∪ Icc x R_end := subset_eq_filter_union_Icc hA hIcc
  have hA'_eq : (A.erase x) ∪ {R_end + 1, R_end + 2} = u ∪ Icc (x + 1) (R_end + 2) :=
    erase_union_pair_eq_filter_union_Icc hA hx hIcc
  have hd_val : (redFinset u).card + u.card = d := rfl
  have hredA : redFinset A = (redFinset u ∪ Icc x R_end) \ Icc (2 * x - d) R_end := by
    rw [hA_eq]
    simpa only [hd_val] using redFinset_union_Icc hu hx hR_odd
  have hredA' : redFinset ((A.erase x) ∪ {R_end + 1, R_end + 2}) =
      (redFinset u ∪ Icc (x + 1) (R_end + 2)) \ Icc (2 * (x + 1) - d) (R_end + 2) := by
    rw [hA'_eq]
    simpa only [hd_val] using redFinset_union_Icc hu1 (by omega) hR2_odd
  have hKx : 2 * x - d ≤ x := by
    by_contra! hgt
    have hx_red : x ∈ redFinset A := by
      rw [hredA]
      simp only [mem_sdiff, mem_union, mem_Icc]
      exact ⟨Or.inr ⟨le_rfl, hx⟩, fun h ↦ by omega⟩
    exact absurd (mem_range.mp (hred hx_red)) (lt_irrefl x)
  have hd_even : Even d := even_card_redFinset_add_card u
  by_cases hxe : Even x
  · have hd_le : d ≤ x := redFinset_add_card_le_of_subset_range_even hu hxe
    have hd_eq : d = x := by
      rw [Nat.even_iff] at hxe hd_even
      omega
    have hpx : paritySwap x = x + 1 := by
      rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxe))]
    have hK1 : 2 * x - d = x := by omega
    have hK2 : 2 * (x + 1) - d = x + 2 := by omega
    rw [hredA', hredA, hK1, hK2, hpx]
    ext z
    simp only [mem_insert, mem_sdiff, mem_union, mem_Icc]
    by_cases hzu : z ∈ redFinset u
    · have hzlt := mem_range.mp (hu_red hzu)
      have hz1 : ¬ (x ≤ z ∧ z ≤ R_end) := by omega
      have hz2 : ¬ (x + 2 ≤ z ∧ z ≤ R_end + 2) := by omega
      have hzne : z ≠ x + 1 := by omega
      simp only [hzu, hz1, hz2, hzne, true_or, true_and, false_or, not_false_eq_true]
    · simp only [hzu, false_or]
      constructor <;> omega
  · have hd_le : d ≤ x + 1 := redFinset_add_card_le_of_subset_range_odd hu hxe
    have hd_eq : d = x + 1 := by
      rw [Nat.even_iff] at hd_even hxe
      omega
    have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hxe (h0 ▸ Even.zero)
    have hpx : paritySwap x = x - 1 := by
      rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxe h))]
    have hx1_even : Even (x - 1) := by rw [Nat.even_iff] at hxe ⊢; omega
    have hx1_mem_u : x - 1 ∈ u := by
      by_contra hnot
      have hu' : u ⊆ range (x - 1) := fun z hz ↦ by
        have hzx := mem_range.mp (hu hz)
        have hne : z ≠ x - 1 := fun h ↦ hnot (h ▸ hz)
        exact mem_range.mpr (by omega)
      have := redFinset_add_card_le_of_subset_range_even hu' hx1_even
      omega
    have hx1_not_rem : x - 1 ∉ remFinset u := by
      have hmax : ∀ z ∈ u.erase (x - 1), z < x - 1 := fun z hz ↦ by
        have hzx := mem_range.mp (hu (mem_of_mem_erase hz))
        have hne := (mem_erase.mp hz).1
        omega
      have hrem_er : remFinset u = remFinset (u.erase (x - 1)) := by
        have h := remFinset_insert_gt_even hmax hx1_even
        rwa [insert_erase hx1_mem_u] at h
      rw [hrem_er]
      intro hmem
      exact (mem_erase.mp (remFinset_subset _ hmem)).1 rfl
    have hx1_red_u : x - 1 ∈ redFinset u := by
      rw [redFinset_def]
      exact mem_sdiff.mpr ⟨hx1_mem_u, hx1_not_rem⟩
    have hK1 : 2 * x - d = x - 1 := by omega
    have hK2 : 2 * (x + 1) - d = x + 1 := by omega
    rw [hredA', hredA, hK1, hK2, hpx]
    ext z
    simp only [mem_insert, mem_sdiff, mem_union, mem_Icc]
    by_cases hzu : z ∈ redFinset u
    · have hzlt := mem_range.mp (hu_red hzu)
      by_cases hzx1 : z = x - 1
      · subst hzx1
        have hz1 : x - 1 ≤ x - 1 ∧ x - 1 ≤ R_end := ⟨le_rfl, by omega⟩
        have hz2 : ¬ (x + 1 ≤ x - 1 ∧ x - 1 ≤ R_end + 2) := by omega
        simp only [hzu, hz1, hz2, true_or, true_and, not_false_eq_true, not_true_eq_false,
          and_false, or_false]
      · have hz1 : ¬ (x - 1 ≤ z ∧ z ≤ R_end) := by omega
        have hz2 : ¬ (x + 1 ≤ z ∧ z ≤ R_end + 2) := by omega
        simp only [hzu, hz1, hz2, hzx1, true_or, true_and, false_or, not_false_eq_true]
    · simp only [hzu, false_or]
      constructor
      · intro h; exfalso; omega
      · rintro (rfl | ⟨⟨_, _⟩, _⟩)
        · exact absurd hx1_red_u hzu
        · omega

/-- Suffix-replacement reduction step for the parity-fixed suffix case: if
`A ⊆ range (R_end + 1)`, `Icc x R_end ⊆ A`, `Even (R_end + 1)`, `x + 2 ≤ b_t`, `¬ Even b_t`,
`b_t - 2 ≤ R_end`, and `redFinset A = redFinset (A.filter (· < x)) ∪ Icc x (b_t - 2)`, then
replacing `x` by `{R_end + 1, R_end + 2}` yields `redFinset (A.filter (· < x)) ∪ Icc (x + 1) b_t`.
-/
theorem redFinset_erase_union_pair_of_red_Icc {A : Finset ℕ} {x R_end b_t : ℕ}
    (hA : A ⊆ range (R_end + 1)) (hx : x ≤ R_end) (hIcc : Icc x R_end ⊆ A)
    (hRe : Even (R_end + 1)) (hxbt : x + 2 ≤ b_t) (hbt_odd : ¬ Even b_t)
    (hbt_le : b_t - 2 ≤ R_end)
    (hred : redFinset A = redFinset (A.filter (· < x)) ∪ Icc x (b_t - 2)) :
    redFinset ((A.erase x) ∪ {R_end + 1, R_end + 2}) =
      redFinset (A.filter (· < x)) ∪ Icc (x + 1) b_t := by
  set u := A.filter (· < x)
  set d := (redFinset u).card + u.card
  have hd_val : (redFinset u).card + u.card = d := rfl
  have hu : u ⊆ range x := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
  have hu1 : u ⊆ range (x + 1) := hu.trans (range_mono (Nat.le_succ x))
  have hu_red : redFinset u ⊆ range x := (redFinset_subset u).trans hu
  have hR_odd : ¬ Even R_end := by rw [Nat.even_iff] at hRe ⊢; omega
  have hR2_odd : ¬ Even (R_end + 2) := by rw [Nat.even_iff] at hRe ⊢; omega
  have hA_eq : A = u ∪ Icc x R_end := subset_eq_filter_union_Icc hA hIcc
  have hA'_eq : (A.erase x) ∪ {R_end + 1, R_end + 2} = u ∪ Icc (x + 1) (R_end + 2) :=
    erase_union_pair_eq_filter_union_Icc hA hx hIcc
  have hredA : redFinset A = (redFinset u ∪ Icc x R_end) \ Icc (2 * x - d) R_end := by
    rw [hA_eq]
    simpa only [hd_val] using redFinset_union_Icc hu hx hR_odd
  have hredA' : redFinset ((A.erase x) ∪ {R_end + 1, R_end + 2}) =
      (redFinset u ∪ Icc (x + 1) (R_end + 2)) \ Icc (2 * (x + 1) - d) (R_end + 2) := by
    rw [hA'_eq]
    simpa only [hd_val] using redFinset_union_Icc hu1 (by omega) hR2_odd
  have hd_even : Even d := even_card_redFinset_add_card u
  have hK_ge : b_t - 1 ≤ 2 * x - d := by
    by_contra! hlt
    have hmem : b_t - 2 ∈ redFinset A := by
      rw [hred]
      exact mem_union_right _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hredA, mem_sdiff, mem_Icc] at hmem
    exact hmem.2 ⟨by omega, hbt_le⟩
  have hK_bound : 2 * x - d = b_t - 1 ∨ b_t + 1 ≤ 2 * x - d := by
    rw [Nat.even_iff] at hd_even hbt_odd
    omega
  have hd_le_2x : d ≤ 2 * x := by
    by_cases hxe : Even x
    · have := redFinset_add_card_le_of_subset_range_even hu hxe; omega
    · have := redFinset_add_card_le_of_subset_range_odd hu hxe; omega
  have hK2 : 2 * (x + 1) - d = (2 * x - d) + 2 := by omega
  rw [hredA', hK2]
  rcases hK_bound with hK_eq | hK_big
  · rw [hK_eq]
    ext z
    simp only [mem_sdiff, mem_union, mem_Icc]
    by_cases hzu : z ∈ redFinset u
    · have hzlt := mem_range.mp (hu_red hzu)
      have hznot : ¬ (b_t - 1 + 2 ≤ z ∧ z ≤ R_end + 2) := by omega
      simp only [hzu, hznot, true_or, true_and, not_false_eq_true]
    · simp only [hzu, false_or]
      constructor <;> omega
  · have hb2_eq : b_t - 2 = R_end := by
      by_contra hne
      have hlt : b_t - 1 ≤ R_end := by omega
      have hmem : b_t - 1 ∈ redFinset A := by
        rw [hredA]
        simp only [mem_sdiff, mem_union, mem_Icc]
        exact ⟨Or.inr ⟨by omega, hlt⟩, fun h ↦ by omega⟩
      rw [hred, mem_union, mem_Icc] at hmem
      rcases hmem with hzu | hI
      · have := mem_range.mp (hu_red hzu); omega
      · omega
    ext z
    simp only [mem_sdiff, mem_union, mem_Icc]
    by_cases hzu : z ∈ redFinset u
    · have hzlt := mem_range.mp (hu_red hzu)
      have hznot : ¬ (2 * x - d + 2 ≤ z ∧ z ≤ R_end + 2) := by omega
      simp only [hzu, hznot, true_or, true_and, not_false_eq_true]
    · simp only [hzu, false_or]
      constructor <;> omega

/-! ### Part 2: Structural suffix-interval decomposition -/

/-- Trivial empty-reduction characterization: `redFinset a = ∅` iff `a` is `range a.card` of even
cardinality. -/
theorem redFinset_eq_empty_suffix {a : Finset ℕ} :
    redFinset a = ∅ ↔ Even a.card ∧ a = range a.card :=
  redFinset_eq_empty_iff a

/-- If the maximum `y` of `redFinset a` is even (`0`-indexed), then `y + 1 ∉ a`. -/
theorem even_max_not_mem_of_redFinset {a : Finset ℕ} (hB' : (redFinset a).Nonempty)
    (heven : Even ((redFinset a).max' hB')) : (redFinset a).max' hB' + 1 ∉ a := by
  intro hmem
  set y := (redFinset a).max' hB'
  have hy_red : y ∈ redFinset a := max'_mem (redFinset a) hB'
  rw [redFinset_def, mem_sdiff] at hy_red
  have hpy_not : paritySwap y ∉ remFinset a :=
    fun h ↦ hy_red.2 ((paritySwap_mem_remFinset_iff a y).mp h)
  have hpy_eq : paritySwap y = y + 1 := by
    rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h heven))]
  rw [hpy_eq] at hpy_not
  have hy1_red : y + 1 ∈ redFinset a := by
    rw [redFinset_def]
    exact mem_sdiff.mpr ⟨hmem, hpy_not⟩
  have := le_max' (redFinset a) (y + 1) hy1_red
  omega

/-- Filtering `a` below `L = if Even y then y + 2 else y + 1` agrees with filtering `≤ y` whenever
`y = (redFinset a).max' hB'`. -/
theorem filter_lt_L_eq_filter_le_max {a : Finset ℕ} (hB' : (redFinset a).Nonempty) :
    let y := (redFinset a).max' hB'
    let L := if Even y then y + 2 else y + 1
    a.filter (· < L) = a.filter (· ≤ y) := by
  intro y L
  ext z
  simp only [mem_filter]
  by_cases hy : Even y
  · have hL : L = y + 2 := ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy))
    have hnot := even_max_not_mem_of_redFinset hB' hy
    rw [hL]
    constructor
    · rintro ⟨hza, hzlt⟩
      refine ⟨hza, ?_⟩
      by_contra! hgt
      have : z = y + 1 := by omega
      subst this
      exact hnot hza
    · rintro ⟨hza, hzle⟩
      exact ⟨hza, by omega⟩
  · have hL : L = y + 1 := ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h))
    rw [hL]
    constructor <;> rintro ⟨hza, hz⟩ <;> exact ⟨hza, by omega⟩

private theorem sort_ge_pairwise (s : Finset ℕ) : (s.sort (· ≥ ·)).Pairwise (· > ·) :=
  ((s.pairwise_sort (· ≥ ·)).and (s.sort_nodup (· ≥ ·))).imp fun h ↦
    lt_of_le_of_ne h.1 h.2.symm

private theorem eq_of_perm_pairwise_gt {xs ys : List ℕ} (hp : xs.Perm ys)
    (hx : xs.Pairwise (· > ·)) (hy : ys.Pairwise (· > ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact hp.nil_eq
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · exact absurd hp.symm (by simp)
    · have hx_gt : ∀ z ∈ xs, z < x := (List.pairwise_cons.mp hx).1
      have hy_gt : ∀ z ∈ ys, z < y := (List.pairwise_cons.mp hy).1
      have hxy : x = y := by
        have hxm : x ∈ y :: ys := hp.subset List.mem_cons_self
        have hym : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp hxm with rfl | hxs
        · rfl
        · rcases List.mem_cons.mp hym with h1 | hys
          · exact h1.symm
          · exact absurd ((hx_gt y hys).trans (hy_gt x hxs)) (lt_irrefl y)
      subst hxy
      congr 1
      exact ih ((List.perm_cons x).mp hp) (List.pairwise_cons.mp hx).2
        (List.pairwise_cons.mp hy).2

private theorem mem_remFinset_odd_bound {a : Finset ℕ} {z : ℕ} (hz_even : Even z)
    (hz1_rem : z + 1 ∈ remFinset a) :
    z ≤ (redFinset (a.filter (· < z))).card + (a.filter (· < z)).card := by
  set xs := a.sort (· ≥ ·)
  have hpw : xs.Pairwise (· > ·) := sort_ge_pairwise a
  have hz1_a : z + 1 ∈ a := remFinset_subset a hz1_rem
  have hz1_xs : z + 1 ∈ xs := (mem_sort (· ≥ ·)).mpr hz1_a
  obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hz1_xs
  have hz1_rev : xs[k] ∈ remRevList xs := by
    rw [hxk, ← remFinset_def]
    exact hz1_rem
  have hk_iff := (mem_remRevList_iff xs hpw hk_lt).mp hz1_rev
  have hz1_odd : ¬ Even (z + 1) := by rw [Nat.even_iff] at hz_even ⊢; omega
  have hleft : ¬ Even xs[k] ∧ ∃ (hk1 : k + 1 < xs.length), xs[k + 1] + 1 = xs[k] ∧
      xs[k] < 2 * (xs.length - k - 1) - (remRevList (xs.drop (k + 2))).card := by
    rcases hk_iff with h1 | ⟨he, _⟩
    · exact h1
    · exfalso; rw [hxk] at he; exact hz1_odd he
  rcases hleft with ⟨_, hk1_lt, hxsuc, hlt_bound⟩
  have hxk1 : xs[k + 1] = z := by omega
  have hdrop2 : xs.drop (k + 2) = (a.filter (· < z)).sort (· ≥ ·) := by
    have hpw_drop : (xs.drop (k + 2)).Pairwise (· > ·) := hpw.drop
    refine eq_of_perm_pairwise_gt
      (List.perm_of_nodup_nodup_toFinset_eq hpw_drop.nodup (sort_nodup _ _) ?_)
      hpw_drop (sort_ge_pairwise _)
    ext w
    simp only [List.mem_toFinset, mem_sort, mem_filter]
    constructor
    · intro hw
      have hwa : w ∈ a := (mem_sort (· ≥ ·)).mp (List.mem_of_mem_drop hw)
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hw
      rw [List.length_drop] at hj_lt
      have hget : (xs.drop (k + 2))[j] = xs[k + 2 + j] := List.getElem_drop
      have hlt_w := List.pairwise_iff_getElem.mp hpw (k + 1) (k + 2 + j) hk1_lt (by omega)
        (by omega)
      rw [hget] at hwa ⊢
      exact ⟨hwa, by omega⟩
    · rintro ⟨hwa, hwz⟩
      have hw_xs : w ∈ xs := (mem_sort (· ≥ ·)).mpr hwa
      obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp hw_xs
      have hkm : k + 2 ≤ m := by
        by_contra! hm_le
        rcases eq_or_lt_of_le (by omega : m ≤ k + 1) with rfl | hmlt
        · omega
        · have := List.pairwise_iff_getElem.mp hpw m (k + 1) hm_lt hk1_lt hmlt
          omega
      have hm_eq : xs[m] = (xs.drop (k + 2))[m - (k + 2)]'(by
          rw [List.length_drop]; omega) := by
        simp [List.getElem_drop, Nat.add_sub_cancel' hkm]
      rw [hm_eq]
      exact List.getElem_mem _
  have hlen_eq : xs.length - k - 1 = (a.filter (· < z)).card + 1 := by
    have hdrop_len : (xs.drop (k + 2)).length = xs.length - (k + 2) := List.length_drop
    rw [hdrop2, length_sort] at hdrop_len
    omega
  rw [hxk, hdrop2, ← remFinset_def, hlen_eq] at hlt_bound
  rw [redFinset_add_card_eq_two_mul_sub]
  have hrem_le : (remFinset (a.filter (· < z))).card ≤ (a.filter (· < z)).card :=
    card_le_card (remFinset_subset _)
  omega

private theorem interval_of_downward_closed {hi : Finset ℕ} {L : ℕ}
    (hL : ∀ z ∈ hi, L ≤ z)
    (hdown : ∀ g z, L ≤ g → g < z → z ∈ hi → g ∈ hi) :
    hi = Ico L (L + hi.card) := by
  by_cases hne : hi.Nonempty
  · set M := hi.max' hne
    have hLM : L ≤ M := hL M (max'_mem hi hne)
    have hIcc : hi = Icc L M := by
      ext z
      simp only [mem_Icc]
      constructor
      · intro hz
        exact ⟨hL z hz, le_max' hi z hz⟩
      · rintro ⟨hzL, hzM⟩
        rcases eq_or_lt_of_le hzM with rfl | hlt
        · exact max'_mem hi hne
        · exact hdown z M hzL hlt (max'_mem hi hne)
    have hcard : hi.card = M + 1 - L := by rw [hIcc, Nat.card_Icc]
    rw [hcard]
    conv_lhs => rw [hIcc]
    ext z
    simp only [mem_Icc, mem_Ico]
    omega
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- Structural suffix-interval decomposition: for `a : Finset ℕ` with nonempty `B' = redFinset a`
and `y = B'.max' hB'`, setting `L := if Even y then y + 2 else y + 1`, we have `Even L`, `y < L`,
`B' ⊆ range L`, `a.filter (· < L) = a.filter (· ≤ y)`, and there exists even `s : ℕ` such that
`a = a.filter (· < L) ∪ Ico L (L + s)`,
`remFinset a = remFinset (a.filter (· < L)) ∪ Ico L (L + s)`, `redFinset (a.filter (· < L)) = B'`,
`a.card = (a.filter (· < L)).card + s`, and when `2 ≤ s`,
`B'.card + (a.filter (· < L)).card = L` and `L + s = a.card + B'.card`. -/
theorem exists_interval_suffix_of_redFinset {a : Finset ℕ} (hB' : (redFinset a).Nonempty) :
    let B' := redFinset a
    let y := B'.max' hB'
    let L := if Even y then y + 2 else y + 1
    Even L ∧ y < L ∧ B' ⊆ range L ∧ a.filter (· < L) = a.filter (· ≤ y) ∧
      ∃ s : ℕ, Even s ∧
        a = a.filter (· < L) ∪ Ico L (L + s) ∧
        remFinset a = remFinset (a.filter (· < L)) ∪ Ico L (L + s) ∧
        redFinset (a.filter (· < L)) = B' ∧
        a.card = (a.filter (· < L)).card + s ∧
        (2 ≤ s → B'.card + (a.filter (· < L)).card = L ∧ L + s = a.card + B'.card) := by
  intro B' y L
  have hL_even : Even L := by
    dsimp only [L]
    split_ifs with hy
    · rcases hy with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    · rcases Nat.not_even_iff_odd.mp hy with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hy_lt_L : y < L := by
    dsimp only [L]
    split_ifs <;> omega
  have hB'_sub : B' ⊆ range L := fun z hz ↦
    mem_range.mpr (lt_of_le_of_lt (le_max' B' z hz) hy_lt_L)
  have hfilt : a.filter (· < L) = a.filter (· ≤ y) := filter_lt_L_eq_filter_le_max hB'
  refine ⟨hL_even, hy_lt_L, hB'_sub, hfilt, ?_⟩
  set hi := a.filter (L ≤ ·)
  set lo := a.filter (· < L)
  have hhi_rem : hi ⊆ remFinset a := fun z hz ↦ by
    have hza := (mem_filter.mp hz).1
    have hzL := (mem_filter.mp hz).2
    by_contra hnot
    have hzB : z ∈ B' := by
      rw [show B' = redFinset a from rfl, redFinset_def]
      exact mem_sdiff.mpr ⟨hza, hnot⟩
    have := mem_range.mp (hB'_sub hzB)
    omega
  have hhi_swap : ∀ z, z ∈ hi ↔ paritySwap z ∈ hi := by
    intro z
    have hstep : ∀ w, w ∈ hi → paritySwap w ∈ hi := fun w hw ↦ by
      have hwL := (mem_filter.mp hw).2
      have hw_rem := hhi_rem hw
      have hpw_rem := (paritySwap_mem_remFinset_iff a w).mpr hw_rem
      have hpw_a := remFinset_subset a hpw_rem
      have hpw_L : L ≤ paritySwap w := by
        rw [paritySwap_def]
        split_ifs with hwe
        · omega
        · have : L < w := lt_of_le_of_ne hwL fun h ↦ hwe (h ▸ hL_even)
          omega
      exact mem_filter.mpr ⟨hpw_a, hpw_L⟩
    constructor
    · exact hstep z
    · intro h
      have := hstep (paritySwap z) h
      rwa [paritySwap_paritySwap] at this
  have hhi_down : ∀ g z, L ≤ g → g < z → z ∈ hi → g ∈ hi := by
    intro g z hgL hgz hz
    by_contra hg_not
    have hfilt_ne : (hi.filter (g < ·)).Nonempty := ⟨z, mem_filter.mpr ⟨hz, hgz⟩⟩
    set w := (hi.filter (g < ·)).min' hfilt_ne
    have hw_filt := min'_mem (hi.filter (g < ·)) hfilt_ne
    have hw_hi : w ∈ hi := (mem_filter.mp hw_filt).1
    have hgw : g < w := (mem_filter.mp hw_filt).2
    have hw_even : Even w := by
      by_contra hw_odd
      have hpw_eq : paritySwap w = w - 1 := by
        rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hw_odd h))]
      have hw1_hi : w - 1 ∈ hi := hpw_eq ▸ (hhi_swap w).mp hw_hi
      have hg_w1 : g < w - 1 := by
        by_contra! hle
        have : w - 1 = g := by omega
        exact hg_not (this ▸ hw1_hi)
      have hle_min := min'_le (hi.filter (g < ·)) (w - 1) (mem_filter.mpr ⟨hw1_hi, hg_w1⟩)
      have hw_L : L ≤ w := (mem_filter.mp hw_hi).2
      have hw_pos : 1 ≤ w := by omega
      omega
    have hw1_not_hi : w - 1 ∉ hi := by
      intro hw1_hi
      rcases eq_or_lt_of_le (by omega : g ≤ w - 1) with heq | hgt
      · exact hg_not (heq ▸ hw1_hi)
      · have hle_min := min'_le (hi.filter (g < ·)) (w - 1) (mem_filter.mpr ⟨hw1_hi, hgt⟩)
        omega
    have hLw2 : L + 2 ≤ w := by
      have : L ≤ g := hgL
      rw [Nat.even_iff] at hL_even hw_even
      omega
    have hw1_not_a : w - 1 ∉ a := fun h ↦ hw1_not_hi (mem_filter.mpr ⟨h, by omega⟩)
    have hw2_not_a : w - 2 ∉ a := by
      intro hw2_a
      have hw2_hi : w - 2 ∈ hi := mem_filter.mpr ⟨hw2_a, by omega⟩
      have hw2_even : Even (w - 2) := by rw [Nat.even_iff] at hw_even ⊢; omega
      have hpw2 : paritySwap (w - 2) = w - 1 := by
        rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hw2_even))]
        omega
      exact hw1_not_hi (hpw2 ▸ (hhi_swap (w - 2)).mp hw2_hi)
    have hu_sub : a.filter (· < w) ⊆ range (w - 2) := fun u hu ↦ by
      have hua := (mem_filter.mp hu).1
      have huw := (mem_filter.mp hu).2
      have hne1 : u ≠ w - 1 := fun h ↦ hw1_not_a (h ▸ hua)
      have hne2 : u ≠ w - 2 := fun h ↦ hw2_not_a (h ▸ hua)
      exact mem_range.mpr (by omega)
    have hw2_even : Even (w - 2) := by rw [Nat.even_iff] at hw_even ⊢; omega
    have hle_bd := redFinset_add_card_le_of_subset_range_even hu_sub hw2_even
    have hw1_rem : w + 1 ∈ remFinset a := by
      have hpw_eq : paritySwap w = w + 1 := by
        rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hw_even))]
      exact hhi_rem (hpw_eq ▸ (hhi_swap w).mp hw_hi)
    have hge_bd := mem_remFinset_odd_bound hw_even hw1_rem
    omega
  have hhi_eq : hi = Ico L (L + hi.card) :=
    interval_of_downward_closed (fun z hz ↦ (mem_filter.mp hz).2) hhi_down
  set s := hi.card
  have hs_even : Even s := by
    have hpair : hi = (hi.filter Even).biUnion fun z ↦ {z, z + 1} := by
      ext z
      simp only [mem_biUnion, mem_filter, mem_insert, mem_singleton]
      constructor
      · intro hz
        by_cases hze : Even z
        · exact ⟨z, ⟨hz, hze⟩, Or.inl rfl⟩
        · have hz1_even : Even (z - 1) := by rw [Nat.even_iff] at hze ⊢; omega
          have hpw : paritySwap z = z - 1 := by
            rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hze h))]
          have hz1_hi : z - 1 ∈ hi := hpw ▸ (hhi_swap z).mp hz
          have hz_pos : 1 ≤ z := Nat.pos_of_ne_zero fun h0 ↦ hze (h0 ▸ Even.zero)
          exact ⟨z - 1, ⟨hz1_hi, hz1_even⟩, Or.inr (by omega)⟩
      · rintro ⟨w, ⟨hw_hi, hw_e⟩, rfl | rfl⟩
        · exact hw_hi
        · have hpw : paritySwap w = w + 1 := by
            rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hw_e))]
          exact hpw ▸ (hhi_swap w).mp hw_hi
    have hdisj : Set.PairwiseDisjoint (hi.filter Even : Set ℕ) fun z ↦ ({z, z + 1} : Finset ℕ) :=
      fun x hx y hy hxy ↦ disjoint_left.mpr fun z hzx hzy ↦ by
        simp only [mem_coe, mem_filter] at hx hy
        simp only [mem_insert, mem_singleton] at hzx hzy
        rw [Nat.even_iff] at hx hy
        omega
    have hcard_eq : s = (hi.filter Even).sum fun z ↦ ({z, z + 1} : Finset ℕ).card := by
      change hi.card = _
      conv_lhs => rw [hpair]
      exact card_biUnion hdisj
    have hsum : ((hi.filter Even).sum fun z ↦ ({z, z + 1} : Finset ℕ).card) =
        2 * (hi.filter Even).card := by
      rw [sum_congr rfl fun z _ ↦ card_pair (by omega : z ≠ z + 1), sum_const, smul_eq_mul]
      ring
    exact ⟨(hi.filter Even).card, by omega⟩
  have ha_eq : a = lo ∪ Ico L (L + s) := by
    rw [← hhi_eq]
    ext z
    simp only [lo, hi, mem_union, mem_filter]
    constructor
    · intro hza
      by_cases hzl : z < L
      · exact Or.inl ⟨hza, hzl⟩
      · exact Or.inr ⟨hza, le_of_not_gt hzl⟩
    · rintro (⟨hza, _⟩ | ⟨hza, _⟩) <;> exact hza
  have hdisj_lo_Ico : Disjoint lo (Ico L (L + s)) := disjoint_left.mpr fun z hz1 hz2 ↦ by
    have := (mem_filter.mp hz1).2
    have := (mem_Ico.mp hz2).1
    omega
  have ha_card : a.card = lo.card + s := by
    conv_lhs => rw [ha_eq]
    rw [card_union_of_disjoint hdisj_lo_Ico, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h_two : 2 ≤ s →
      remFinset a = remFinset lo ∪ Ico L (L + s) ∧
        redFinset lo = B' ∧ B'.card + lo.card = L := fun hs2 ↦ by
    have hIco_eq : Ico L (L + s) = Icc L (L + s - 1) := by
      ext z; simp only [mem_Ico, mem_Icc]; omega
    have hR_odd : ¬ Even (L + s - 1) := by
      rw [Nat.even_iff] at hL_even hs_even ⊢; omega
    have hlo_sub : lo ⊆ range L := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
    have hrem := remFinset_union_Icc hlo_sub (by omega : L ≤ L + s - 1) hR_odd
    rw [← hIco_eq, ← ha_eq] at hrem
    have hL_rem : L ∈ remFinset a := hhi_rem (by
      rw [hhi_eq, mem_Ico]; exact ⟨le_rfl, by omega⟩)
    rw [hrem, mem_union] at hL_rem
    have hK_le : 2 * L - ((redFinset lo).card + lo.card) ≤ L := by
      rcases hL_rem with hlo_r | hI
      · exact absurd (mem_range.mp (hlo_sub (remFinset_subset lo hlo_r))) (lt_irrefl L)
      · exact (mem_Icc.mp hI).1
    have hK_ge := redFinset_add_card_le_of_subset_range_even hlo_sub hL_even
    have hK_eq : 2 * L - ((redFinset lo).card + lo.card) = L := by omega
    rw [hK_eq, ← hIco_eq] at hrem
    have hred_eq : redFinset lo = B' := by
      change redFinset lo = redFinset a
      rw [redFinset_def, redFinset_def, hrem, ha_eq]
      ext z
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hz1, hz2⟩
        exact ⟨Or.inl hz1, fun h ↦ h.elim hz2 fun hI ↦ disjoint_left.mp hdisj_lo_Ico hz1 hI⟩
      · rintro ⟨hz1 | hzI, hnot⟩
        · exact ⟨hz1, fun h ↦ hnot (Or.inl h)⟩
        · exact absurd (Or.inr hzI) hnot
    refine ⟨hrem, hred_eq, ?_⟩
    rw [← hred_eq]
    omega
  refine ⟨s, hs_even, ha_eq, ?_, ?_, ha_card, ?_⟩
  · rcases eq_or_ne s 0 with hs0 | hs_pos
    · have ha_lo : a = lo := by rw [ha_eq, hs0, Nat.add_zero, Ico_self, union_empty]
      rw [hs0, Nat.add_zero, Ico_self, union_empty, ha_lo]
    · have hs2 : 2 ≤ s := by rcases hs_even with ⟨k, hk⟩; omega
      exact (h_two hs2).1
  · rcases eq_or_ne s 0 with hs0 | hs_pos
    · have ha_lo : a = lo := by rw [ha_eq, hs0, Nat.add_zero, Ico_self, union_empty]
      rw [← ha_lo]
    · have hs2 : 2 ≤ s := by rcases hs_even with ⟨k, hk⟩; omega
      exact (h_two hs2).2.1
  · intro hs2
    exact ⟨(h_two hs2).2.2, by omega⟩

/-- Upper-bound corollary for the suffix-interval decomposition: if `a.card + 1 = l`,
`(redFinset a).card + 1 = t`, and `t ≤ 2 * n - l`, then `L + s + 1 < 2 * n` whenever `2 ≤ s`, and
also whenever `L ≤ x` with `x + 1 < 2 * n`. -/
theorem suffix_interval_upper_bound {n l t s : ℕ} {a : Finset ℕ} (hB' : (redFinset a).Nonempty)
    (ha_card : a.card + 1 = l) (hB_card : (redFinset a).card + 1 = t) (ht_le : t ≤ 2 * n - l)
    (hs_sum : 2 ≤ s →
      (if Even ((redFinset a).max' hB') then (redFinset a).max' hB' + 2
       else (redFinset a).max' hB' + 1) + s = a.card + (redFinset a).card) :
    let L := if Even ((redFinset a).max' hB') then (redFinset a).max' hB' + 2
      else (redFinset a).max' hB' + 1
    (2 ≤ s → L + s + 1 < 2 * n) ∧
      (∀ x : ℕ, Even s → L ≤ x → x + 1 < 2 * n → L + s + 1 < 2 * n) := by
  intro L
  have hbd2 : 2 ≤ s → L + s + 1 < 2 * n := fun hs2 ↦ by
    have hsum := hs_sum hs2
    have hlt_l : 1 ≤ l := by omega
    have hlt_t : 1 ≤ t := by omega
    omega
  refine ⟨hbd2, fun x hs_even hLx hx2n ↦ ?_⟩
  rcases eq_or_ne s 0 with rfl | hs_pos
  · omega
  · have hs2 : 2 ≤ s := by rcases hs_even with ⟨k, hk⟩; omega
    exact hbd2 hs2

/-! ### Part 3: Parity-fixed suffix decomposition and `bBarFinset` -/

/-- A finset `B : Finset ℕ` has a parity-fixed suffix if it admits a nonempty suffix interval
`Icc x y ⊆ B` bounded above by `y` that is closed under `paritySwap`. -/
@[expose] def hasParityFixedSuffix (B : Finset ℕ) : Prop :=
  ∃ x y : ℕ, x ≤ y ∧ Icc x y ⊆ B ∧ (∀ z ∈ B, z ≤ y) ∧
    (∀ z ∈ Icc x y, paritySwap z ∈ Icc x y)

/-- Definitional characterization of `hasParityFixedSuffix`. -/
theorem hasParityFixedSuffix_def (B : Finset ℕ) :
    hasParityFixedSuffix B ↔
      ∃ x y : ℕ, x ≤ y ∧ Icc x y ⊆ B ∧ (∀ z ∈ B, z ≤ y) ∧
        (∀ z ∈ Icc x y, paritySwap z ∈ Icc x y) := Iff.rfl

/-- A nonempty finset `B` has a parity-fixed suffix if and only if its maximum `y = B.max' hB`
is odd (`¬ Even y`, corresponding to 1-indexed even) and `y - 1 ∈ B`. -/
theorem hasParityFixedSuffix_iff {B : Finset ℕ} (hB : B.Nonempty) :
    hasParityFixedSuffix B ↔ ¬ Even (B.max' hB) ∧ B.max' hB - 1 ∈ B := by
  rw [hasParityFixedSuffix_def]
  constructor
  · rintro ⟨x, y, hxy, hsub, hmax, hswap⟩
    have hy_eq : y = B.max' hB := le_antisymm (le_max' B y (hsub (mem_Icc.mpr ⟨hxy, le_rfl⟩)))
      (max'_le B hB y hmax)
    have hy_swap : paritySwap y ∈ Icc x y := hswap y (mem_Icc.mpr ⟨hxy, le_rfl⟩)
    have hodd : ¬ Even y := by
      intro he
      have hpw : paritySwap y = y + 1 := by
        rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h he))]
      have hle := (mem_Icc.mp hy_swap).2
      omega
    have hpw : paritySwap y = y - 1 := by
      rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h))]
    rw [← hy_eq]
    exact ⟨hodd, hsub (hpw ▸ hy_swap)⟩
  · rintro ⟨hodd, hpred⟩
    set y := B.max' hB
    have hy_pos : 1 ≤ y := Nat.pos_of_ne_zero fun h0 ↦ hodd (h0 ▸ Even.zero)
    refine ⟨y - 1, y, by omega, fun z hz ↦ ?_, fun z hz ↦ le_max' B z hz, fun z hz ↦ ?_⟩
    · rcases eq_or_lt_of_le (mem_Icc.mp hz).2 with rfl | hlt
      · exact max'_mem B hB
      · have hze : z = y - 1 := by have := (mem_Icc.mp hz).1; omega
        exact hze ▸ hpred
    · have hz_eq : z = y - 1 ∨ z = y := by have := mem_Icc.mp hz; omega
      have hy1_even : Even (y - 1) := by rw [Nat.even_iff] at hodd ⊢; omega
      rcases hz_eq with rfl | rfl
      · have hpw : paritySwap (y - 1) = y := by
          rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy1_even))]
          omega
        rw [hpw]
        exact mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have hpw : paritySwap y = y - 1 := by
          rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h))]
        rw [hpw]
        exact mem_Icc.mpr ⟨le_rfl, by omega⟩

/-- Maximum entry of a nonempty single-column tableau `T` equals `T.1 l 0`. -/
theorem max'_toColFinset {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1)))
    (hne : (toColFinset T).Nonempty) : (toColFinset T).max' hne = T.1 l 0 := by
  refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_)
    (le_max' _ _ ((mem_toColFinset T).mpr ⟨l, by simp, rfl⟩))
  obtain ⟨i, hi, rfl⟩ := (mem_toColFinset T).mp hz
  rcases eq_or_lt_of_le (by omega : i ≤ l) with rfl | hlt
  · exact le_rfl
  · exact (T.strictMono_colZero hlt (by simp)).le

/-- Tableau-level characterization of `hasParityFixedSuffix`: for `b : BoundedSSYT (2 * n)
(vertical t)` with `2 ≤ t`, `toColFinset b` has a parity-fixed suffix if and only if
`¬ Even (b.1 (t - 1) 0)` and `b.1 (t - 2) 0 = b.1 (t - 1) 0 - 1`. -/
theorem hasParityFixedSuffix_toColFinset_iff {n t : ℕ}
    (b : BoundedSSYT (2 * n) (vertical t)) (ht : 2 ≤ t) :
    hasParityFixedSuffix (toColFinset b) ↔
      ¬ Even (b.1 (t - 1) 0) ∧ b.1 (t - 2) 0 = b.1 (t - 1) 0 - 1 := by
  have ht1 : t = (t - 1) + 1 := by omega
  have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; omega)
  have hmax : (toColFinset b).max' hne = b.1 (t - 1) 0 := by
    have hcast : ∀ (k : ℕ) (hk : k + 1 = t) (T : BoundedSSYT (2 * n) (vertical t)),
        (toColFinset T).max' (card_pos.mp (by rw [card_toColFinset T]; omega)) = T.1 k 0 := by
      rintro k rfl T; exact max'_toColFinset T _
    exact hcast (t - 1) (by omega) b
  rw [hasParityFixedSuffix_iff hne, hmax]
  have hlt_top : b.1 (t - 2) 0 < b.1 (t - 1) 0 := b.strictMono_colZero (by omega) (by omega)
  constructor
  · rintro ⟨hodd, hpred⟩
    refine ⟨hodd, ?_⟩
    obtain ⟨i, hi, hieq⟩ := (mem_toColFinset b).mp hpred
    rcases lt_trichotomy i (t - 2) with hlt | rfl | hgt
    · have := b.strictMono_colZero hlt (by omega)
      omega
    · exact hieq
    · have : i = t - 1 := by omega
      subst this
      omega
  · rintro ⟨hodd, hpred⟩
    refine ⟨hodd, (mem_toColFinset b).mpr ⟨t - 2, by omega, hpred⟩⟩

/-- Length `r` of the maximal contiguous suffix interval ending at the top entry of `b`. -/
@[expose] def maxSuffixIntervalLen {n t : ℕ} (b : BoundedSSYT (2 * n) (vertical t)) : ℕ :=
  let S := (range t).filter fun i ↦
    Icc (b.1 (t - 1) 0 - i) (b.1 (t - 1) 0) ⊆ toColFinset b
  if h : S.Nonempty then S.max' h else 0

/-- Definitional formula for `maxSuffixIntervalLen`. -/
theorem maxSuffixIntervalLen_def {n t : ℕ} (b : BoundedSSYT (2 * n) (vertical t)) :
    maxSuffixIntervalLen b =
      let S := (range t).filter fun i ↦
        Icc (b.1 (t - 1) 0 - i) (b.1 (t - 1) 0) ⊆ toColFinset b
      if h : S.Nonempty then S.max' h else 0 := rfl

/-- Exact specification of `maxSuffixIntervalLen b` when `b` is symplectic of height `2 ≤ t`
with a parity-fixed suffix. -/
theorem maxSuffixIntervalLen_spec {n t : ℕ} (b : BoundedSSYT (2 * n) (vertical t))
    (ht : 2 ≤ t) (hb : IsSymplectic b) (hodd : ¬ Even (b.1 (t - 1) 0))
    (hpred : b.1 (t - 1) 0 - 1 ∈ toColFinset b) :
    let r := maxSuffixIntervalLen b
    let b_t := b.1 (t - 1) 0
    1 ≤ r ∧ r < t ∧ 2 ≤ b_t - r ∧ Icc (b_t - r) b_t ⊆ toColFinset b ∧
      b_t - r - 1 ∉ toColFinset b := by
  set b_t := b.1 (t - 1) 0
  set S := (range t).filter fun i ↦ Icc (b_t - i) b_t ⊆ toColFinset b
  have hbt_sym : 2 * (t - 1) ≤ b_t :=
    (isSymplectic_iff.mp hb) (t - 1) (by simp; omega)
  have hbt_ge : 2 * (t - 1) + 1 ≤ b_t := by
    by_contra! hlt
    have heq : b_t = 2 * (t - 1) := by omega
    exact hodd (heq ▸ ⟨t - 1, by omega⟩)
  have hbt_mem : b_t ∈ toColFinset b := (mem_toColFinset b).mpr ⟨t - 1, by omega, rfl⟩
  have h1S : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), fun z hz ↦ by
    rcases eq_or_lt_of_le (mem_Icc.mp hz).2 with rfl | hlt
    · exact hbt_mem
    · have : z = b_t - 1 := by have := (mem_Icc.mp hz).1; omega
      exact this ▸ hpred⟩
  have hSne : S.Nonempty := ⟨1, h1S⟩
  set r := S.max' hSne
  have hr_eq : maxSuffixIntervalLen b = r := by
    rw [maxSuffixIntervalLen_def]
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd hSne h
  have hr_mem : r ∈ S := max'_mem S hSne
  have hr_lt : r < t := mem_range.mp (mem_filter.mp hr_mem).1
  have hr_Icc : Icc (b_t - r) b_t ⊆ toColFinset b := (mem_filter.mp hr_mem).2
  have h1r : 1 ≤ r := le_max' S 1 h1S
  have hbr : 2 ≤ b_t - r := by omega
  have hmiss : b_t - r - 1 ∉ toColFinset b := by
    intro hmem
    have hIcc1 : Icc (b_t - (r + 1)) b_t ⊆ toColFinset b := fun z hz ↦ by
      have hz' := mem_Icc.mp hz
      by_cases hze : z = b_t - r - 1
      · exact hze ▸ hmem
      · exact hr_Icc (mem_Icc.mpr ⟨by omega, hz'.2⟩)
    have hcard_Icc : (Icc (b_t - (r + 1)) b_t).card = r + 2 := by
      rw [Nat.card_Icc]; omega
    have hcard_le : r + 2 ≤ (toColFinset b).card := by
      rw [← hcard_Icc]; exact card_le_card hIcc1
    rw [card_toColFinset b] at hcard_le
    have hr1_S : r + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hIcc1⟩
    have := le_max' S (r + 1) hr1_S
    omega
  rw [hr_eq]
  exact ⟨h1r, hr_lt, hbr, hr_Icc, hmiss⟩

/-- Existence and uniqueness of the maximal suffix interval length `r` for a symplectic column
`b` of height `2 ≤ t` with `¬ Even (b.1 (t - 1) 0)` and `b.1 (t - 1) 0 - 1 ∈ toColFinset b`. -/
theorem exists_max_suffix_interval {n t : ℕ} (b : BoundedSSYT (2 * n) (vertical t))
    (ht : 2 ≤ t) (hb : IsSymplectic b) (hodd : ¬ Even (b.1 (t - 1) 0))
    (hpred : b.1 (t - 1) 0 - 1 ∈ toColFinset b) :
    ∃! r : ℕ, 1 ≤ r ∧ r < t ∧ 2 ≤ b.1 (t - 1) 0 - r ∧
      Icc (b.1 (t - 1) 0 - r) (b.1 (t - 1) 0) ⊆ toColFinset b ∧
      b.1 (t - 1) 0 - r - 1 ∉ toColFinset b := by
  refine ⟨maxSuffixIntervalLen b, maxSuffixIntervalLen_spec b ht hb hodd hpred, ?_⟩
  rintro r' ⟨_, _, hbr', hIcc', hmiss'⟩
  obtain ⟨_, _, hbr, hIcc, hmiss⟩ := maxSuffixIntervalLen_spec b ht hb hodd hpred
  set r := maxSuffixIntervalLen b
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmiss' (hIcc (mem_Icc.mpr ⟨by omega, by omega⟩))
  · exact hmiss (hIcc' (mem_Icc.mpr ⟨by omega, by omega⟩))

/-- The reduced-rank finset `bBarFinset B b_t r = (B.erase (b_t - 1)).erase b_t ∪ {b_t - r - 1}`.
-/
@[expose] def bBarFinset (B : Finset ℕ) (b_t r : ℕ) : Finset ℕ :=
  (B.erase (b_t - 1)).erase b_t ∪ {b_t - r - 1}

/-- Definitional formula for `bBarFinset`. -/
theorem bBarFinset_def (B : Finset ℕ) (b_t r : ℕ) :
    bBarFinset B b_t r = (B.erase (b_t - 1)).erase b_t ∪ {b_t - r - 1} := rfl

/-- Rewrites `bBarFinset B b_t r` as `B.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2)`.
-/
theorem bBarFinset_eq_filter_union_Icc {B : Finset ℕ} {b_t r : ℕ}
    (hr : 1 ≤ r) (hbr : 2 ≤ b_t - r) (hIcc : Icc (b_t - r) b_t ⊆ B)
    (hmiss : b_t - r - 1 ∉ B) (hmax : ∀ z ∈ B, z ≤ b_t) :
    bBarFinset B b_t r = B.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) := by
  rw [bBarFinset_def]
  ext z
  simp only [mem_union, mem_erase, mem_singleton, mem_filter, mem_Icc]
  constructor
  · rintro (⟨hzbt, hz1, hzB⟩ | rfl)
    · have hzle := hmax z hzB
      by_cases hzl : z < b_t - r - 1
      · exact Or.inl ⟨hzB, hzl⟩
      · have hne : z ≠ b_t - r - 1 := fun h ↦ hmiss (h ▸ hzB)
        exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨le_rfl, by omega⟩
  · rintro (⟨hzB, hzl⟩ | ⟨hz1, hz2⟩)
    · exact Or.inl ⟨by omega, by omega, hzB⟩
    · rcases eq_or_lt_of_le hz1 with rfl | hgt
      · exact Or.inr rfl
      · exact Or.inl ⟨by omega, by omega, hIcc (mem_Icc.mpr ⟨by omega, by omega⟩)⟩

/-- Cardinality of `bBarFinset B b_t r` equals `t - 1` when `B.card = t`. -/
theorem bBarFinset_card {B : Finset ℕ} {t b_t r : ℕ} (hcard : B.card = t)
    (hr : 1 ≤ r) (hbr : 2 ≤ b_t - r) (hIcc : Icc (b_t - r) b_t ⊆ B)
    (hmiss : b_t - r - 1 ∉ B) :
    (bBarFinset B b_t r).card = t - 1 := by
  rw [bBarFinset_def]
  have hbt : b_t ∈ B := hIcc (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hbt1 : b_t - 1 ∈ B := hIcc (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hbt_er : b_t ∈ B.erase (b_t - 1) := mem_erase.mpr ⟨by omega, hbt⟩
  have hdisj : Disjoint ((B.erase (b_t - 1)).erase b_t) {b_t - r - 1} :=
    disjoint_singleton_right.mpr fun h ↦
      hmiss (erase_subset _ _ (erase_subset _ _ h))
  rw [card_union_of_disjoint hdisj, card_singleton, card_erase_of_mem hbt_er,
    card_erase_of_mem hbt1, hcard]
  have h2le : 2 ≤ t := by
    rw [← hcard]
    have h2sub : ({b_t - 1, b_t} : Finset ℕ) ⊆ B := fun z hz ↦ by
      rcases mem_insert.mp hz with rfl | hz1
      · exact hbt1
      · rw [mem_singleton.mp hz1]; exact hbt
    simpa [card_pair (by omega : b_t - 1 ≠ b_t)] using card_le_card h2sub
  omega

/-- Range inclusion for `bBarFinset B b_t r`. -/
theorem bBarFinset_subset_range {B : Finset ℕ} {m b_t r : ℕ}
    (hB : B ⊆ range m) (hb : b_t ∈ B) :
    bBarFinset B b_t r ⊆ range m := by
  rw [bBarFinset_def]
  intro z hz
  rcases mem_union.mp hz with hz1 | hz2
  · exact hB (erase_subset _ _ (erase_subset _ _ hz1))
  · rw [mem_singleton.mp hz2, mem_range]
    have hlt := mem_range.mp (hB hb)
    omega

private theorem card_filter_lt_orderEmbOfFin {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    (S.filter (· < S.orderEmbOfFin rfl ⟨i, hi⟩)).card = i := by
  have himg : S.filter (· < S.orderEmbOfFin rfl ⟨i, hi⟩) =
      (range i).image (fun k : ℕ ↦
        if hk : k < S.card then S.orderEmbOfFin rfl ⟨k, hk⟩ else 0) := by
    ext z
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · intro ⟨hz, hzx⟩
      obtain ⟨⟨k, hk⟩, rfl⟩ : z ∈ Set.range (S.orderEmbOfFin rfl) := by
        simpa [range_orderEmbOfFin] using hz
      have hki : k < i := (S.orderEmbOfFin rfl).lt_iff_lt.mp hzx
      exact ⟨k, hki, by simp [hk]⟩
    · rintro ⟨k, hki, rfl⟩
      have hk := hki.trans hi
      simp only [hk, ↓reduceDIte]
      exact ⟨orderEmbOfFin_mem _ _ _, (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hki)⟩
  rw [himg, card_image_of_injOn, card_range]
  intro a ha b hb hab
  rw [coe_range, Set.mem_Iio] at ha hb
  dsimp only at hab
  simp only [ha.trans hi, hb.trans hi, ↓reduceDIte] at hab
  exact congrArg Fin.val ((S.orderEmbOfFin rfl).injective hab)

/-- Symplecticity of `bBarFinset B b_t r` proved directly via `2 * (t - 1) ≤ b_t` and
`i ≤ t - 2`. -/
theorem isSymplecticFinset_bBarFinset {B : Finset ℕ} {t b_t r : ℕ}
    (hB : IsSymplecticFinset B) (hcard : B.card = t) (ht : 2 ≤ t)
    (hr : 1 ≤ r) (hrt : r < t) (hbr : 2 ≤ b_t - r) (hIcc : Icc (b_t - r) b_t ⊆ B)
    (hmiss : b_t - r - 1 ∉ B) (hmax : ∀ z ∈ B, z ≤ b_t) (hsym : 2 * (t - 1) ≤ b_t) :
    IsSymplecticFinset (bBarFinset B b_t r) := by
  set B_bar := bBarFinset B b_t r
  set u := B.filter (· < b_t - r - 1)
  have hB_bar_eq : B_bar = u ∪ Icc (b_t - r - 1) (b_t - 2) :=
    bBarFinset_eq_filter_union_Icc hr hbr hIcc hmiss hmax
  have hB_eq : B = u ∪ Icc (b_t - r) b_t := by
    ext z
    simp only [u, mem_union, mem_filter, mem_Icc]
    constructor
    · intro hz
      have hzle := hmax z hz
      by_cases hzl : z < b_t - r - 1
      · exact Or.inl ⟨hz, hzl⟩
      · have hne : z ≠ b_t - r - 1 := fun h ↦ hmiss (h ▸ hz)
        exact Or.inr ⟨by omega, hzle⟩
    · rintro (⟨hz, _⟩ | hzI)
      · exact hz
      · exact hIcc (mem_Icc.mpr hzI)
  have hdisj_uB : Disjoint u (Icc (b_t - r) b_t) := disjoint_left.mpr fun z hz1 hz2 ↦ by
    have := (mem_filter.mp hz1).2
    have := (mem_Icc.mp hz2).1
    omega
  have hu_card : u.card = t - r - 1 := by
    have hc := congrArg Finset.card hB_eq
    rw [hcard, card_union_of_disjoint hdisj_uB, Nat.card_Icc] at hc
    omega
  have hB_bar_card : B_bar.card = t - 1 := bBarFinset_card hcard hr hbr hIcc hmiss
  have hu_sym : IsSymplecticFinset u := isSymplecticFinset_subset (filter_subset _ _) hB
  rw [isSymplecticFinset_iff]
  intro i hi
  rw [hB_bar_card] at hi
  set x := B_bar.orderEmbOfFin rfl ⟨i, hi.trans_eq hB_bar_card.symm⟩
  have hx_mem : x ∈ B_bar := orderEmbOfFin_mem B_bar rfl _
  have hflt_card : (B_bar.filter (· < x)).card = i :=
    card_filter_lt_orderEmbOfFin (hi.trans_eq hB_bar_card.symm)
  by_cases hi_u : i < t - r - 1
  · have hx_u : x ∈ u := by
      by_contra hnot
      rw [hB_bar_eq, mem_union, mem_Icc] at hx_mem
      have hx_ge : b_t - r - 1 ≤ x := (hx_mem.resolve_left hnot).1
      have hsub_u : u ⊆ B_bar.filter (· < x) := fun z hz ↦ by
        have hzB : z ∈ B_bar := hB_bar_eq ▸ mem_union_left _ hz
        have hzl := (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨hzB, by omega⟩
      have := card_le_card hsub_u
      omega
    have hflt_eq : B_bar.filter (· < x) = u.filter (· < x) := by
      ext z
      simp only [hB_bar_eq, mem_filter, mem_union, mem_Icc]
      have hxl := (mem_filter.mp hx_u).2
      constructor
      · rintro ⟨hz | hzI, hzx⟩
        · exact ⟨hz, hzx⟩
        · omega
      · rintro ⟨hz, hzx⟩
        exact ⟨Or.inl hz, hzx⟩
    have hy_card : i < u.card := by omega
    set y := u.orderEmbOfFin rfl ⟨i, hy_card⟩
    have hy_mem : y ∈ u := orderEmbOfFin_mem u rfl _
    have hy_flt : (u.filter (· < y)).card = i := card_filter_lt_orderEmbOfFin hy_card
    have hxy : x = y := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hss : u.filter (· < x) ⊂ u.filter (· < y) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by
            have := mem_filter.mp hz; exact mem_filter.mpr ⟨this.1, this.2.trans hlt⟩,
            fun h ↦ absurd hlt (by simpa [hx_u] using congrArg (x ∈ ·) h)⟩
        have := card_lt_card hss
        rw [← hflt_eq, hflt_card, hy_flt] at this
        exact lt_irrefl i this
      · have hss : u.filter (· < y) ⊂ u.filter (· < x) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by
            have := mem_filter.mp hz; exact mem_filter.mpr ⟨this.1, this.2.trans hgt⟩,
            fun h ↦ absurd hgt (by simpa [hy_mem] using congrArg (y ∈ ·) h)⟩
        have := card_lt_card hss
        rw [← hflt_eq, hflt_card, hy_flt] at this
        exact lt_irrefl i this
    rw [hxy]
    exact hu_sym i hy_card
  · have hx_not_u : x ∉ u := by
      intro hxu
      have hsub : B_bar.filter (· < x) ⊆ u.erase x := fun z hz ↦ by
        have hzx := (mem_filter.mp hz).2
        have hzB := (mem_filter.mp hz).1
        rw [hB_bar_eq, mem_union, mem_Icc] at hzB
        have hxl := (mem_filter.mp hxu).2
        rcases hzB with hzu | hzI
        · exact mem_erase.mpr ⟨hzx.ne, hzu⟩
        · omega
      have hu_pos : 1 ≤ u.card := card_pos.mpr ⟨x, hxu⟩
      have := card_le_card hsub
      rw [hflt_card, card_erase_of_mem hxu] at this
      omega
    rw [hB_bar_eq, mem_union, mem_Icc] at hx_mem
    rcases hx_mem.resolve_left hx_not_u with ⟨hx1, hx2⟩
    have hflt_eq : B_bar.filter (· < x) = u ∪ Ico (b_t - r - 1) x := by
      ext z
      simp only [hB_bar_eq, mem_filter, mem_union, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨hzu | hzI, hzx⟩
        · exact Or.inl hzu
        · exact Or.inr ⟨hzI.1, hzx⟩
      · rintro (hzu | ⟨hz1, hz2⟩)
        · have hzl := (mem_filter.mp hzu).2
          exact ⟨Or.inl hzu, by omega⟩
        · exact ⟨Or.inr ⟨hz1, by omega⟩, hz2⟩
    have hdisj_ux : Disjoint u (Ico (b_t - r - 1) x) := disjoint_left.mpr fun z hz1 hz2 ↦ by
      have := (mem_filter.mp hz1).2
      have := (mem_Ico.mp hz2).1
      omega
    have hcard_eq : i = u.card + (x - (b_t - r - 1)) := by
      rw [← hflt_card, hflt_eq, card_union_of_disjoint hdisj_ux, Nat.card_Ico]
    omega

/-- Combinatorial $R$-matrix action on `((range (2 * n)).erase (b_t - 1), B.erase b_t)` in the
parity-fixed suffix case. -/
theorem columnRMatrixFinset_bBarFinset {n b_t r : ℕ} {B : Finset ℕ}
    (hB : B ⊆ range (2 * n)) (hr : 1 ≤ r) (hbr : 2 ≤ b_t - r)
    (hIcc : Icc (b_t - r) b_t ⊆ B) (hmiss : b_t - r - 1 ∉ B) (hmax : ∀ z ∈ B, z ≤ b_t) :
    columnRMatrixFinset ((range (2 * n)).erase (b_t - 1)) (B.erase b_t) =
      (bBarFinset B b_t r, (range (2 * n)).erase (b_t - r - 1)) := by
  set u := B.filter (· < b_t - r - 1)
  have hu : u ⊆ range (b_t - r - 1) := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
  have hbt : b_t < 2 * n := mem_range.mp (hB (hIcc (mem_Icc.mpr ⟨by omega, le_rfl⟩)))
  have hBer : B.erase b_t = u ∪ Icc (b_t - r) (b_t - 1) := by
    ext z
    simp only [u, mem_erase, mem_union, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hzbt, hzB⟩
      have hzle := hmax z hzB
      by_cases hzl : z < b_t - r - 1
      · exact Or.inl ⟨hzB, hzl⟩
      · have hne : z ≠ b_t - r - 1 := fun h ↦ hmiss (h ▸ hzB)
        exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨hzB, hzl⟩ | ⟨hz1, hz2⟩)
      · exact ⟨by omega, hzB⟩
      · exact ⟨by omega, hIcc (mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  have hcam := columnRMatrixFinset_camel (m := 2 * n) (r := b_t - r) (s := b_t - 1)
    (by omega) (by omega) (by omega) hu
  rw [show b_t - r - 1 = b_t - r - 1 from rfl, show b_t - 1 - 1 = b_t - 2 by omega,
    ← hBer, ← bBarFinset_eq_filter_union_Icc hr hbr hIcc hmiss hmax] at hcam
  exact hcam

/-- Inverse combinatorial $R$-matrix action on
`(bBarFinset B b_t r, (range (2 * n)).erase (b_t - r - 1))`. -/
theorem columnRMatrixFinset_bBarFinset_inv {n b_t r : ℕ} {B : Finset ℕ}
    (hB : B ⊆ range (2 * n)) (hr : 1 ≤ r) (hbr : 2 ≤ b_t - r)
    (hIcc : Icc (b_t - r) b_t ⊆ B) (hmiss : b_t - r - 1 ∉ B) (hmax : ∀ z ∈ B, z ≤ b_t) :
    columnRMatrixFinset (bBarFinset B b_t r) ((range (2 * n)).erase (b_t - r - 1)) =
      ((range (2 * n)).erase (b_t - 1), B.erase b_t) := by
  have hinv := columnRMatrixFinset_involutive ((range (2 * n)).erase (b_t - 1)) (B.erase b_t)
  rwa [columnRMatrixFinset_bBarFinset hB hr hbr hIcc hmiss hmax] at hinv

/-- Suffix decomposition and inverse reduction step for `bBarFinset B b_t r`: if
`redFinset a_bar = bBarFinset B b_t r` with `a_bar.card + 1 = l` and `t ≤ 2 * n - l`, then
`a_bar` splits into `(a_bar.filter (· < b_t - r - 1)) ∪ Icc (b_t - r - 1) (b_t - 2 + s)` with
`Even s`, `(a_bar.filter (· < b_t - r - 1)).card + r + s = a_bar.card`, `b_t - 2 + s + 2 < 2 * n`,
and replacing `b_t - r - 1` by `{b_t - 2 + s + 1, b_t - 2 + s + 2}` reduces to `B`. -/
theorem bBar_suffix_decomposition {n l t b_t r : ℕ} {B a_bar : Finset ℕ}
    (hB : B ⊆ range (2 * n)) (hcard : B.card = t) (ht : 2 ≤ t)
    (hr : 1 ≤ r) (hbr : 2 ≤ b_t - r) (hIcc : Icc (b_t - r) b_t ⊆ B)
    (hmiss : b_t - r - 1 ∉ B) (hmax : ∀ z ∈ B, z ≤ b_t) (hodd : ¬ Even b_t)
    (hred : redFinset a_bar = bBarFinset B b_t r)
    (ha_card : a_bar.card + 1 = l) (ht_le : t ≤ 2 * n - l) :
    ∃ s : ℕ, Even s ∧
      a_bar = a_bar.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2 + s) ∧
      (a_bar.filter (· < b_t - r - 1)).card + r + s = a_bar.card ∧
      b_t - 2 + s + 2 < 2 * n ∧
      redFinset ((a_bar.erase (b_t - r - 1)) ∪ {b_t - 2 + s + 1, b_t - 2 + s + 2}) = B := by
  set B_bar := bBarFinset B b_t r
  have hB_bar_eq : B_bar = B.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) :=
    bBarFinset_eq_filter_union_Icc hr hbr hIcc hmiss hmax
  have hB_bar_card : B_bar.card = t - 1 := bBarFinset_card hcard hr hbr hIcc hmiss
  have hB_bar_ne : B_bar.Nonempty := card_pos.mp (by omega)
  have hred_ne : (redFinset a_bar).Nonempty := hred ▸ hB_bar_ne
  have hy_eq : (redFinset a_bar).max' hred_ne = b_t - 2 := by
    refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) (le_max' _ _ ?_)
    · rw [hred, hB_bar_eq, mem_union, mem_filter, mem_Icc] at hz
      rcases hz with ⟨_, hzl⟩ | ⟨_, hz2⟩
      · omega
      · exact hz2
    · rw [hred, hB_bar_eq, mem_union, mem_Icc]
      exact Or.inr ⟨by omega, le_rfl⟩
  have hy_odd : ¬ Even (b_t - 2) := by rw [Nat.even_iff] at hodd ⊢; omega
  have hL_eq : (if Even ((redFinset a_bar).max' hred_ne) then
      (redFinset a_bar).max' hred_ne + 2 else (redFinset a_bar).max' hred_ne + 1) = b_t - 1 := by
    rw [hy_eq, ite_eq_right_iff.mpr (fun h ↦ False.elim (hy_odd h))]
    omega
  obtain ⟨_, _, _, _, s, hs_even, ha_split, hrem_split, hred_lo, ha_card_split, hs_two⟩ :=
    exists_interval_suffix_of_redFinset hred_ne
  rw [hL_eq] at ha_split hrem_split hred_lo ha_card_split hs_two
  have hIcc_sub : Icc (b_t - r - 1) (b_t - 2) ⊆ a_bar := fun z hz ↦ by
    have hzB : z ∈ B_bar := hB_bar_eq ▸ mem_union_right _ hz
    exact redFinset_subset a_bar (hred ▸ hzB)
  have hfilt_eq : a_bar.filter (· < b_t - 1) =
      a_bar.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) := by
    ext z
    simp only [mem_union, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hza, hzl⟩
      by_cases hzr : z < b_t - r - 1
      · exact Or.inl ⟨hza, hzr⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨hza, hzr⟩ | hzI)
      · exact ⟨hza, by omega⟩
      · exact ⟨hIcc_sub (mem_Icc.mpr hzI), by omega⟩
  have hIco_union : Icc (b_t - r - 1) (b_t - 2) ∪ Ico (b_t - 1) (b_t - 1 + s) =
      Icc (b_t - r - 1) (b_t - 2 + s) := by
    ext z
    simp only [mem_union, mem_Icc, mem_Ico]
    omega
  have ha_eq2 : a_bar = a_bar.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2 + s) := by
    conv_lhs => rw [ha_split, hfilt_eq, union_assoc, hIco_union]
  have hdisj_filt : Disjoint (a_bar.filter (· < b_t - r - 1)) (Icc (b_t - r - 1) (b_t - 2)) :=
    disjoint_left.mpr fun z hz1 hz2 ↦ by
      have := (mem_filter.mp hz1).2
      have := (mem_Icc.mp hz2).1
      omega
  have hfilt_card : (a_bar.filter (· < b_t - 1)).card =
      (a_bar.filter (· < b_t - r - 1)).card + r := by
    rw [hfilt_eq, card_union_of_disjoint hdisj_filt, Nat.card_Icc]
    omega
  have hub := suffix_interval_upper_bound (n := n) (l := l) (t := t) (s := s) hred_ne
    ha_card (by rw [hred, hB_bar_card]; omega) ht_le fun hs2 ↦ by
      rw [hL_eq]
      exact (hs_two hs2).2
  have hL_val : (if Even ((redFinset a_bar).max' hred_ne) then
      (redFinset a_bar).max' hred_ne + 2 else (redFinset a_bar).max' hred_ne + 1) = b_t - 1 :=
    hL_eq
  have hbd2 : b_t - 2 + s + 2 < 2 * n := by
    rcases eq_or_ne s 0 with rfl | hs_pos
    · have hbt_lt : b_t < 2 * n := mem_range.mp (hB (hIcc (mem_Icc.mpr ⟨by omega, le_rfl⟩)))
      omega
    · have hs2 : 2 ≤ s := by rcases hs_even with ⟨k, hk⟩; omega
      have h1 := hub.1 hs2
      rw [hL_val] at h1
      omega
  have hsub_range : a_bar ⊆ range (b_t - 2 + s + 1) := fun z hz ↦ by
    have hz' := hz
    rw [ha_eq2, mem_union, mem_filter, mem_Icc] at hz'
    rcases hz' with ⟨_, hzl⟩ | ⟨_, hz2⟩ <;> exact mem_range.mpr (by omega)
  have hIcc_a : Icc (b_t - r - 1) (b_t - 2 + s) ⊆ a_bar := fun z hz ↦
    ha_eq2 ▸ mem_union_right _ hz
  have hRe : Even (b_t - 2 + s + 1) := by
    rw [Nat.even_iff] at hodd hs_even ⊢
    omega
  have hred_u : redFinset (a_bar.filter (· < b_t - r - 1)) = B.filter (· < b_t - r - 1) := by
    set ua := a_bar.filter (· < b_t - r - 1)
    set da := (redFinset ua).card + ua.card
    have hda_val : (redFinset ua).card + ua.card = da := rfl
    have hua : ua ⊆ range (b_t - r - 1) := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
    have hRs_odd : ¬ Even (b_t - 2 + s) := by rw [Nat.even_iff] at hodd hs_even ⊢; omega
    have hred_a : redFinset a_bar =
        (redFinset ua ∪ Icc (b_t - r - 1) (b_t - 2 + s)) \
          Icc (2 * (b_t - r - 1) - da) (b_t - 2 + s) := by
      rw [ha_eq2]
      simpa only [hda_val] using
        redFinset_union_Icc hua (by omega : b_t - r - 1 ≤ b_t - 2 + s) hRs_odd
    have hK_ge : b_t - 1 ≤ 2 * (b_t - r - 1) - da := by
      by_contra! hlt
      have hmem : b_t - 2 ∈ redFinset a_bar := by
        rw [hred, hB_bar_eq]
        exact mem_union_right _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [hred_a, mem_sdiff, mem_Icc] at hmem
      exact hmem.2 ⟨by omega, by omega⟩
    ext z
    have h_eq := hred_a.symm.trans (hred.trans hB_bar_eq)
    have hmem_iff : z ∈ (redFinset ua ∪ Icc (b_t - r - 1) (b_t - 2 + s)) \
        Icc (2 * (b_t - r - 1) - da) (b_t - 2 + s) ↔
        z ∈ B.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2) := by
      rw [h_eq]
    simp only [mem_sdiff, mem_union, mem_Icc, mem_filter] at hmem_iff
    have hua_red : redFinset ua ⊆ range (b_t - r - 1) := (redFinset_subset ua).trans hua
    by_cases hzr : z < b_t - r - 1
    · have hz1 : ¬ (b_t - r - 1 ≤ z ∧ z ≤ b_t - 2 + s) := by omega
      have hz2 : ¬ (2 * (b_t - r - 1) - da ≤ z ∧ z ≤ b_t - 2 + s) := by omega
      have hz3 : ¬ (b_t - r - 1 ≤ z ∧ z ≤ b_t - 2) := by omega
      simp only [hzr, hz1, hz2, hz3, mem_filter, and_true, or_false, not_false_eq_true]
        at hmem_iff ⊢
      exact hmem_iff
    · constructor
      · intro hzu
        exfalso
        exact hzr (mem_range.mp (hua_red hzu))
      · intro hz
        exact absurd (mem_filter.mp hz).2 hzr
  have hred_step := redFinset_erase_union_pair_of_red_Icc hsub_range (by omega) hIcc_a hRe
    (by omega) hodd (by omega) (by rw [hred, hB_bar_eq, hred_u])
  have hB_eq : B.filter (· < b_t - r - 1) ∪ Icc (b_t - r) b_t = B := by
    ext z
    simp only [mem_union, mem_filter, mem_Icc]
    constructor
    · rintro (⟨hzB, _⟩ | hzI)
      · exact hzB
      · exact hIcc (mem_Icc.mpr hzI)
    · intro hzB
      have hzle := hmax z hzB
      by_cases hzl : z < b_t - r - 1
      · exact Or.inl ⟨hzB, hzl⟩
      · have hne : z ≠ b_t - r - 1 := fun h ↦ hmiss (h ▸ hzB)
        exact Or.inr ⟨by omega, hzle⟩
  rw [show b_t - r - 1 + 1 = b_t - r by omega, hred_u, hB_eq] at hred_step
  exact ⟨s, hs_even, ha_eq2, by omega, hbd2, hred_step⟩

end Papers.arxiv_2607_25976
