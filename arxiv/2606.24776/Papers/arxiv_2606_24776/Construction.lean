module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu, "A disproof of the uniform
   witness conjecture", arXiv:2606.24776, https://arxiv.org/abs/2606.24776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24776.Criterion

/-!
# Counterexample Construction and Cardinality Formula

This module constructs the pattern family `disproofPattern` and its uniform extension
`disproofFamily` over a finite ground type `α` equipped with two distinct points `v₁, v₂` and
two disjoint `r`-element subsets `T, L ⊆ univ \ {v₁, v₂}`, and establishes its exact cardinality
formula.

## Main declarations

* `Papers.arxiv_2606_24776.disproofCenter`, `Papers.arxiv_2606_24776.disproofTail`:
  the fixed small core `C = {v₁, v₂} ∪ T ∪ L` and its complement `U = univ \ C`.
* `Papers.arxiv_2606_24776.disproofPattern`, `Papers.arxiv_2606_24776.disproofFamily`:
  the modified `v₁`-star pattern family `𝒫` and its `(d + 1)`-uniform extension `ℱ(𝒫, U)`.
* `Papers.arxiv_2606_24776.extensionFamily_disproofStarPattern`: identification of the
  unmodified `v₁`-star extension with `Finset.starFamily v₁ (d + 1)`.
* `Papers.arxiv_2606_24776.card_disproofFamily`: exact cardinality formula for
  `disproofFamily d v₁ v₂ T L`.

## Source correspondence

From `uniform_witness_disproof.tex` (`arXiv:2606.24776`):

* Section 2 construction (`uniform_witness_disproof.tex:218-228`): `disproofCenter`,
  `disproofTail`, `disproofStarPattern`, `disproofRemovedPattern`, `disproofAddedPattern`,
  `disproofPattern`, and `disproofFamily`.
* Claim `\label{claim:main-count}` (`uniform_witness_disproof.tex:229-239`):
  `extensionFamily_disproofStarPattern` and `card_disproofFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24776

open Finset
open scoped Nat

/-! ### Core pattern construction -/

section DisproofPatterns

variable {α : Type*} [DecidableEq α]

/-- The small core `C = {v₁, v₂} ∪ T ∪ L` inside `α`. -/
def disproofCenter (v₁ v₂ : α) (T L : Finset α) : Finset α :=
  insert v₁ (insert v₂ (T ∪ L))

/-- The `v₁`-star patterns inside `C`: `{P ⊆ C | v₁ ∈ P ∧ #P ≤ d + 1}`. -/
def disproofStarPattern (d : ℕ) (v₁ v₂ : α) (T L : Finset α) : Finset (Finset α) :=
  (disproofCenter v₁ v₂ T L).powerset.filter (fun P ↦ v₁ ∈ P ∧ #P ≤ d + 1)

/-- The removed patterns `{ {v₁} ∪ T ∪ Y | Y ⊂ L }`. -/
def disproofRemovedPattern (v₁ : α) (T L : Finset α) : Finset (Finset α) :=
  (L.powerset.erase L).image (fun Y ↦ insert v₁ (T ∪ Y))

/-- The added patterns `{ {v₂} ∪ T ∪ Y | Y ⊆ L }`. -/
def disproofAddedPattern (v₂ : α) (T L : Finset α) : Finset (Finset α) :=
  L.powerset.image (fun Y ↦ insert v₂ (T ∪ Y))

/-- The modified pattern family `(starPart \ remPart) ∪ addPart` inside `2^C`. -/
def disproofPattern (d : ℕ) (v₁ v₂ : α) (T L : Finset α) : Finset (Finset α) :=
  (disproofStarPattern d v₁ v₂ T L \ disproofRemovedPattern v₁ T L) ∪
    disproofAddedPattern v₂ T L

/-- Definitional unfolding of `disproofCenter`. -/
theorem disproofCenter_def (v₁ v₂ : α) (T L : Finset α) :
    disproofCenter v₁ v₂ T L = insert v₁ (insert v₂ (T ∪ L)) := by
  unfold disproofCenter
  rfl

/-- Definitional unfolding of `disproofStarPattern`. -/
theorem disproofStarPattern_def (d : ℕ) (v₁ v₂ : α) (T L : Finset α) :
    disproofStarPattern d v₁ v₂ T L =
      (disproofCenter v₁ v₂ T L).powerset.filter (fun P ↦ v₁ ∈ P ∧ #P ≤ d + 1) := by
  unfold disproofStarPattern
  rfl

/-- Definitional unfolding of `disproofRemovedPattern`. -/
theorem disproofRemovedPattern_def (v₁ : α) (T L : Finset α) :
    disproofRemovedPattern v₁ T L = (L.powerset.erase L).image (fun Y ↦ insert v₁ (T ∪ Y)) := by
  unfold disproofRemovedPattern
  rfl

/-- Definitional unfolding of `disproofAddedPattern`. -/
theorem disproofAddedPattern_def (v₂ : α) (T L : Finset α) :
    disproofAddedPattern v₂ T L = L.powerset.image (fun Y ↦ insert v₂ (T ∪ Y)) := by
  unfold disproofAddedPattern
  rfl

/-- Definitional unfolding of `disproofPattern`. -/
theorem disproofPattern_def (d : ℕ) (v₁ v₂ : α) (T L : Finset α) :
    disproofPattern d v₁ v₂ T L =
      (disproofStarPattern d v₁ v₂ T L \ disproofRemovedPattern v₁ T L) ∪
        disproofAddedPattern v₂ T L := by
  unfold disproofPattern
  rfl

/-- Membership in `disproofCenter`. -/
@[simp, grind =]
theorem mem_disproofCenter {v₁ v₂ x : α} {T L : Finset α} :
    x ∈ disproofCenter v₁ v₂ T L ↔ x = v₁ ∨ x = v₂ ∨ x ∈ T ∨ x ∈ L := by
  simp [disproofCenter_def, Finset.mem_insert, Finset.mem_union]

/-- Membership in `disproofStarPattern`. -/
@[simp, grind =]
theorem mem_disproofStarPattern {d : ℕ} {v₁ v₂ : α} {T L P : Finset α} :
    P ∈ disproofStarPattern d v₁ v₂ T L ↔
      P ⊆ disproofCenter v₁ v₂ T L ∧ v₁ ∈ P ∧ #P ≤ d + 1 := by
  simp [disproofStarPattern_def, Finset.mem_filter, Finset.mem_powerset]

/-- Membership in `disproofRemovedPattern`. -/
@[simp, grind =]
theorem mem_disproofRemovedPattern {v₁ : α} {T L P : Finset α} :
    P ∈ disproofRemovedPattern v₁ T L ↔ ∃ Y ⊂ L, P = insert v₁ (T ∪ Y) := by
  simp only [disproofRemovedPattern_def, Finset.mem_image, Finset.mem_erase, Finset.mem_powerset,
    Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨Y, ⟨hne, hsub⟩, rfl⟩
    exact ⟨Y, ⟨hsub, hne⟩, rfl⟩
  · rintro ⟨Y, ⟨hsub, hne⟩, rfl⟩
    exact ⟨Y, ⟨hne, hsub⟩, rfl⟩

/-- Membership in `disproofAddedPattern`. -/
@[simp, grind =]
theorem mem_disproofAddedPattern {v₂ : α} {T L P : Finset α} :
    P ∈ disproofAddedPattern v₂ T L ↔ ∃ Y ⊆ L, P = insert v₂ (T ∪ Y) := by
  simp only [disproofAddedPattern_def, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨Y, hsub, rfl⟩
    exact ⟨Y, hsub, rfl⟩
  · rintro ⟨Y, hsub, rfl⟩
    exact ⟨Y, hsub, rfl⟩

/-- Membership in `disproofPattern`. -/
@[simp, grind =]
theorem mem_disproofPattern {d : ℕ} {v₁ v₂ : α} {T L P : Finset α} :
    P ∈ disproofPattern d v₁ v₂ T L ↔
      (P ∈ disproofStarPattern d v₁ v₂ T L ∧ P ∉ disproofRemovedPattern v₁ T L) ∨
        P ∈ disproofAddedPattern v₂ T L := by
  simp [disproofPattern_def]

end DisproofPatterns

section DisproofTailAndFamily

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The complement `U = univ \ C` of the core inside `α`. -/
def disproofTail (v₁ v₂ : α) (T L : Finset α) : Finset α :=
  Finset.univ \ disproofCenter v₁ v₂ T L

/-- The counterexample `(d + 1)`-uniform family `ℱ(𝒫, U)`. -/
def disproofFamily (d : ℕ) (v₁ v₂ : α) (T L : Finset α) : Finset (Finset α) :=
  extensionFamily d (disproofPattern d v₁ v₂ T L) (disproofTail v₁ v₂ T L)

/-- Definitional unfolding of `disproofTail`. -/
theorem disproofTail_def (v₁ v₂ : α) (T L : Finset α) :
    disproofTail v₁ v₂ T L = Finset.univ \ disproofCenter v₁ v₂ T L := by
  unfold disproofTail
  rfl

/-- Definitional unfolding of `disproofFamily`. -/
theorem disproofFamily_def (d : ℕ) (v₁ v₂ : α) (T L : Finset α) :
    disproofFamily d v₁ v₂ T L =
      extensionFamily d (disproofPattern d v₁ v₂ T L) (disproofTail v₁ v₂ T L) := by
  unfold disproofFamily
  rfl

/-- Membership in `disproofTail`. -/
@[simp, grind =]
theorem mem_disproofTail {v₁ v₂ x : α} {T L : Finset α} :
    x ∈ disproofTail v₁ v₂ T L ↔ x ∉ disproofCenter v₁ v₂ T L := by
  simp [disproofTail_def]

/-- `disproofCenter` and `disproofTail` are disjoint. -/
theorem disjoint_disproofCenter_tail (v₁ v₂ : α) (T L : Finset α) :
    Disjoint (disproofCenter v₁ v₂ T L) (disproofTail v₁ v₂ T L) :=
  Finset.disjoint_sdiff

/-- `disproofCenter` and `disproofTail` cover `Finset.univ`. -/
theorem disproofCenter_union_tail (v₁ v₂ : α) (T L : Finset α) :
    disproofCenter v₁ v₂ T L ∪ disproofTail v₁ v₂ T L = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

end DisproofTailAndFamily

/-! ### Structural properties and Claim 2.2 (counting) -/

section DisproofCountingHelpers

variable {α : Type*} [DecidableEq α]

/-- Exact cardinality of `insert v (T ∪ Y)` when `v ∉ T`, `v ∉ Y`, and `Disjoint T Y`. -/
theorem card_insert_union_of_disjoint {v : α} {T Y : Finset α}
    (hvT : v ∉ T) (hvY : v ∉ Y) (hTY : Disjoint T Y) :
    #(insert v (T ∪ Y)) = 1 + #T + #Y := by
  have hvTY : v ∉ T ∪ Y := Finset.notMem_union.mpr ⟨hvT, hvY⟩
  rw [Finset.card_insert_of_notMem hvTY, Finset.card_union_of_disjoint hTY]
  omega

private lemma insert_union_injOn {v : α} {T L : Finset α} (hvL : v ∉ L) (hTL : Disjoint T L) :
    Set.InjOn (fun Y : Finset α ↦ insert v (T ∪ Y)) (L.powerset : Set (Finset α)) := by
  intro Y₁ hY₁ Y₂ hY₂ hEq
  dsimp only at hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hY₁ hY₂
  have h1 : insert v (T ∪ Y₁) ∩ L = Y₁ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    refine ⟨?_, fun hx ↦ ⟨Or.inr (Or.inr hx), hY₁ hx⟩⟩
    rintro ⟨rfl | hxT | hxY, hxL⟩
    · exact False.elim (hvL hxL)
    · exact False.elim (Finset.disjoint_left.mp hTL hxT hxL)
    · exact hxY
  have h2 : insert v (T ∪ Y₂) ∩ L = Y₂ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    refine ⟨?_, fun hx ↦ ⟨Or.inr (Or.inr hx), hY₂ hx⟩⟩
    rintro ⟨rfl | hxT | hxY, hxL⟩
    · exact False.elim (hvL hxL)
    · exact False.elim (Finset.disjoint_left.mp hTL hxT hxL)
    · exact hxY
  rw [← h1, hEq, h2]

/-- Cardinality of the core `C = {v₁, v₂} ∪ T ∪ L`. -/
theorem card_disproofCenter {v₁ v₂ : α} {T L : Finset α} (hv : v₁ ≠ v₂)
    (hv₁T : v₁ ∉ T) (hv₂T : v₂ ∉ T) (hv₁L : v₁ ∉ L) (hv₂L : v₂ ∉ L) (hTL : Disjoint T L) :
    #(disproofCenter v₁ v₂ T L) = #T + #L + 2 := by
  rw [disproofCenter_def]
  have hv₂TL : v₂ ∉ T ∪ L := Finset.notMem_union.mpr ⟨hv₂T, hv₂L⟩
  have hv₁TL : v₁ ∉ insert v₂ (T ∪ L) := by
    rw [Finset.mem_insert]
    rintro (rfl | h)
    · exact hv rfl
    · exact (Finset.notMem_union.mpr ⟨hv₁T, hv₁L⟩) h
  rw [Finset.card_insert_of_notMem hv₁TL, Finset.card_insert_of_notMem hv₂TL,
    Finset.card_union_of_disjoint hTL]

/-- Every pattern in `disproofPattern` is a subset of `disproofCenter`. -/
theorem disproofPattern_subset_center {d : ℕ} {v₁ v₂ : α} {T L P : Finset α}
    (hP : P ∈ disproofPattern d v₁ v₂ T L) :
    P ⊆ disproofCenter v₁ v₂ T L := by
  rcases mem_disproofPattern.mp hP with ⟨hstar, _⟩ | hadd
  · exact (mem_disproofStarPattern.mp hstar).1
  · obtain ⟨Y, hYL, rfl⟩ := mem_disproofAddedPattern.mp hadd
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxT | hxY
    · exact mem_disproofCenter.mpr (Or.inr (Or.inl rfl))
    · exact mem_disproofCenter.mpr (Or.inr (Or.inr (Or.inl hxT)))
    · exact mem_disproofCenter.mpr (Or.inr (Or.inr (Or.inr (hYL hxY))))

/-- Every pattern in `disproofPattern` has size at most `d + 1` provided `#T + #L ≤ d`. -/
theorem card_le_of_mem_disproofPattern {d : ℕ} {v₁ v₂ : α} {T L P : Finset α}
    (hbound : #T + #L ≤ d) (hP : P ∈ disproofPattern d v₁ v₂ T L) :
    #P ≤ d + 1 := by
  rcases mem_disproofPattern.mp hP with ⟨hstar, _⟩ | hadd
  · exact (mem_disproofStarPattern.mp hstar).2.2
  · obtain ⟨Y, hYL, rfl⟩ := mem_disproofAddedPattern.mp hadd
    have hcard : #(insert v₂ (T ∪ Y)) ≤ 1 + #T + #Y := by
      have h1 : #(insert v₂ (T ∪ Y)) ≤ #(T ∪ Y) + 1 := Finset.card_insert_le _ _
      have h2 : #(T ∪ Y) ≤ #T + #Y := Finset.card_union_le T Y
      omega
    have hYLcard : #Y ≤ #L := Finset.card_le_card hYL
    omega

end DisproofCountingHelpers

section DisproofCounting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Cardinality of the tail `U = univ \ C`. -/
theorem card_disproofTail {v₁ v₂ : α} {T L : Finset α} (hv : v₁ ≠ v₂)
    (hv₁T : v₁ ∉ T) (hv₂T : v₂ ∉ T) (hv₁L : v₁ ∉ L) (hv₂L : v₂ ∉ L) (hTL : Disjoint T L) :
    #(disproofTail v₁ v₂ T L) = Fintype.card α - (#T + #L) - 2 := by
  rw [disproofTail_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_disproofCenter hv hv₁T hv₂T hv₁L hv₂L hTL]
  omega

/-- The extension of the `v₁`-star pattern family inside `C` into `U` equals
`Finset.starFamily v₁ (d + 1)`. -/
theorem extensionFamily_disproofStarPattern (d : ℕ) (v₁ v₂ : α) (T L : Finset α) :
    extensionFamily d (disproofStarPattern d v₁ v₂ T L) (disproofTail v₁ v₂ T L) =
      PaperLib.Finset.starFamily v₁ (d + 1) := by
  let C := disproofCenter v₁ v₂ T L
  let U := disproofTail v₁ v₂ T L
  have hCU : Disjoint C U := disjoint_disproofCenter_tail v₁ v₂ T L
  have hCsub : ∀ P ∈ disproofStarPattern d v₁ v₂ T L, P ⊆ C :=
    fun P hP ↦ (mem_disproofStarPattern.mp hP).1
  ext F
  rw [PaperLib.Finset.mem_starFamily]
  constructor
  · intro hF
    refine ⟨sized_extensionFamily hCU hCsub hF, ?_⟩
    obtain ⟨P, hP, _, A, _, rfl⟩ := mem_extensionFamily.mp hF
    exact Finset.mem_union_left A (mem_disproofStarPattern.mp hP).2.1
  · rintro ⟨hFcard, hv₁F⟩
    refine mem_extensionFamily.mpr ⟨F ∩ C, ?_, ?_, F ∩ U, ?_, ?_⟩
    · refine mem_disproofStarPattern.mpr ⟨Finset.inter_subset_right,
        Finset.mem_inter.mpr ⟨hv₁F, mem_disproofCenter.mpr (Or.inl rfl)⟩, ?_⟩
      exact (Finset.card_le_card Finset.inter_subset_left).trans hFcard.le
    · exact (Finset.card_le_card Finset.inter_subset_left).trans hFcard.le
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      have hdisj : Disjoint (F ∩ C) (F ∩ U) := hCU.mono Finset.inter_subset_right
        Finset.inter_subset_right
      have hunion : (F ∩ C) ∪ (F ∩ U) = F := by
        rw [← Finset.inter_union_distrib_left, disproofCenter_union_tail, Finset.inter_univ]
      have hsum : #(F ∩ C) + #(F ∩ U) = #F := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    · rw [← Finset.inter_union_distrib_left, disproofCenter_union_tail, Finset.inter_univ]

/-- Exact cardinality of `disproofFamily`:
`#(disproofFamily d v₁ v₂ T L)` equals
`(Fintype.card α - 1).choose d + (Fintype.card α - 2 * r - 2).choose (d - 2 * r)`
when `#T = r`, `#L = r`, and `2 * r ≤ d`. -/
theorem card_disproofFamily {d r : ℕ} {v₁ v₂ : α} {T L : Finset α}
    (hv : v₁ ≠ v₂) (hv₁T : v₁ ∉ T) (hv₂T : v₂ ∉ T) (hv₁L : v₁ ∉ L) (hv₂L : v₂ ∉ L)
    (hTL : Disjoint T L) (hT : #T = r) (hL : #L = r) (h2r : 2 * r ≤ d) :
    #(disproofFamily d v₁ v₂ T L) =
      (Fintype.card α - 1).choose d + (Fintype.card α - 2 * r - 2).choose (d - 2 * r) := by
  let C := disproofCenter v₁ v₂ T L
  let U := disproofTail v₁ v₂ T L
  let starP := disproofStarPattern d v₁ v₂ T L
  let remP := disproofRemovedPattern v₁ T L
  let addP := disproofAddedPattern v₂ T L
  let addP' := (L.powerset.erase L).image (fun Y ↦ insert v₂ (T ∪ Y))
  let topSet := insert v₂ (T ∪ L)
  have hCU : Disjoint C U := disjoint_disproofCenter_tail v₁ v₂ T L
  have hstar_sub : ∀ P ∈ starP, P ⊆ C := fun P hP ↦ (mem_disproofStarPattern.mp hP).1
  have hrem_sub_star : remP ⊆ starP := by
    intro P hP
    obtain ⟨Y, hYL, rfl⟩ := mem_disproofRemovedPattern.mp hP
    refine mem_disproofStarPattern.mpr ⟨?_, Finset.mem_insert_self v₁ _, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hxT | hxY
      · exact mem_disproofCenter.mpr (Or.inl rfl)
      · exact mem_disproofCenter.mpr (Or.inr (Or.inr (Or.inl hxT)))
      · exact mem_disproofCenter.mpr (Or.inr (Or.inr (Or.inr (hYL.subset hxY))))
    · have hv₁Y : v₁ ∉ Y := fun h ↦ hv₁L (hYL.subset h)
      have hTY : Disjoint T Y := hTL.mono_right hYL.subset
      have hYlt : #Y < #L := Finset.card_lt_card hYL
      rw [card_insert_union_of_disjoint hv₁T hv₁Y hTY]
      omega
  have hrem_sub : ∀ P ∈ remP, P ⊆ C := fun P hP ↦ hstar_sub P (hrem_sub_star hP)
  have hadd_sub : ∀ P ∈ addP, P ⊆ C := by
    intro P hP
    obtain ⟨Y, hYL, rfl⟩ := mem_disproofAddedPattern.mp hP
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxT | hxY
    · exact mem_disproofCenter.mpr (Or.inr (Or.inl rfl))
    · exact mem_disproofCenter.mpr (Or.inr (Or.inr (Or.inl hxT)))
    · exact mem_disproofCenter.mpr (Or.inr (Or.inr (Or.inr (hYL hxY))))
  have hdisj_star_add : Disjoint starP addP := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    have hv₁P : v₁ ∈ P := (mem_disproofStarPattern.mp hP1).2.1
    obtain ⟨Y, hYL, rfl⟩ := mem_disproofAddedPattern.mp hP2
    simp only [Finset.mem_insert, Finset.mem_union] at hv₁P
    rcases hv₁P with h | h | h
    · exact hv h
    · exact hv₁T h
    · exact hv₁L (hYL h)
  have hdisj_sdiff_add : Disjoint (starP \ remP) addP :=
    hdisj_star_add.mono_left Finset.sdiff_subset
  have hsdiff_sub : ∀ P ∈ starP \ remP, P ⊆ C :=
    fun P hP ↦ hstar_sub P (Finset.sdiff_subset hP)
  rw [disproofFamily_def, disproofPattern_def, extensionFamily_union,
    Finset.card_union_of_disjoint
      (disjoint_extensionFamily hCU hsdiff_sub hadd_sub hdisj_sdiff_add),
    extensionFamily_sdiff hCU hstar_sub hrem_sub]
  have hExt_rem_sub : extensionFamily d remP U ⊆ extensionFamily d starP U :=
    extensionFamily_mono hrem_sub_star U
  rw [Finset.card_sdiff_of_subset hExt_rem_sub]
  have hstar_card : #(extensionFamily d starP U) = (Fintype.card α - 1).choose d := by
    rw [show extensionFamily d starP U = PaperLib.Finset.starFamily v₁ (d + 1) from
      extensionFamily_disproofStarPattern d v₁ v₂ T L]
    simpa using PaperLib.Finset.card_starFamily v₁ (Nat.succ_pos d)
  have hrem_card : #(extensionFamily d remP U) =
      ∑ Y ∈ L.powerset.erase L, (#U).choose (d + 1 - (1 + r + #Y)) := by
    rw [card_extensionFamily hCU fun P hP ↦
      ⟨hrem_sub P hP, (mem_disproofStarPattern.mp (hrem_sub_star hP)).2.2⟩]
    rw [show remP = (L.powerset.erase L).image (fun Y ↦ insert v₁ (T ∪ Y)) from rfl,
      Finset.sum_image]
    · refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hYL : Y ⊆ L := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hY)
      have hv₁Y : v₁ ∉ Y := fun h ↦ hv₁L (hYL h)
      have hTY : Disjoint T Y := hTL.mono_right hYL
      rw [card_insert_union_of_disjoint hv₁T hv₁Y hTY, hT]
    · exact (insert_union_injOn hv₁L hTL).mono (Finset.coe_subset.mpr (Finset.erase_subset L _))
  have hadd_split : addP = insert topSet addP' := by
    ext P
    simp only [addP, addP', topSet, Finset.mem_insert, mem_disproofAddedPattern, Finset.mem_image,
      Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨Y, hYL, rfl⟩
      by_cases hY : Y = L
      · subst hY
        exact Or.inl rfl
      · exact Or.inr ⟨Y, ⟨hY, hYL⟩, rfl⟩
    · rintro (rfl | ⟨Y, ⟨_, hYL⟩, rfl⟩)
      · exact ⟨L, Subset.rfl, rfl⟩
      · exact ⟨Y, hYL, rfl⟩
  have htop_not : topSet ∉ addP' := by
    intro hmem
    obtain ⟨Y, hY, hEq⟩ := Finset.mem_image.mp hmem
    have hYL := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hY)
    have hne := Finset.ne_of_mem_erase hY
    exact hne (insert_union_injOn hv₂L hTL (Finset.mem_powerset.mpr hYL)
      (Finset.mem_powerset.mpr Subset.rfl) hEq)
  have hadd'_sub : ∀ P ∈ addP', P ⊆ C := fun P hP ↦ by
    apply hadd_sub
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hP
    exact mem_disproofAddedPattern.mpr ⟨Y, Finset.mem_powerset.mp (Finset.mem_of_mem_erase hY), rfl⟩
  have hadd'_le : ∀ P ∈ addP', #P ≤ d + 1 := fun P hP ↦ by
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hP
    have hYL := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hY)
    have hv₂Y : v₂ ∉ Y := fun h ↦ hv₂L (hYL h)
    have hTY : Disjoint T Y := hTL.mono_right hYL
    rw [card_insert_union_of_disjoint hv₂T hv₂Y hTY, hT]
    have hYcard : #Y ≤ r := hL ▸ Finset.card_le_card hYL
    omega
  have htop_sub : topSet ⊆ C := hadd_sub topSet (mem_disproofAddedPattern.mpr ⟨L, Subset.rfl, rfl⟩)
  have htop_card_eq : #topSet = 1 + 2 * r := by
    rw [show topSet = insert v₂ (T ∪ L) from rfl, card_insert_union_of_disjoint hv₂T hv₂L hTL, hT,
      hL]
    omega
  have htop_le : #topSet ≤ d + 1 := by omega
  have hadd_eq : extensionFamily d addP U =
      extensionFamily d {topSet} U ∪ extensionFamily d addP' U := by
    rw [hadd_split, show insert topSet addP' = {topSet} ∪ addP' from rfl, extensionFamily_union]
  have hdisj_top_add' : Disjoint ({topSet} : Finset (Finset α)) addP' :=
    Finset.disjoint_singleton_left.mpr htop_not
  have hadd_card : #(extensionFamily d addP U) =
      (#U).choose (d - 2 * r) + #(extensionFamily d remP U) := by
    rw [hadd_eq, Finset.card_union_of_disjoint
      (disjoint_extensionFamily hCU (by simpa using htop_sub) hadd'_sub hdisj_top_add')]
    have htop_ext : #(extensionFamily d {topSet} U) = (#U).choose (d - 2 * r) := by
      rw [card_extensionFamily_singleton hCU htop_sub htop_le, htop_card_eq]
      congr 1
      omega
    have hadd'_ext : #(extensionFamily d addP' U) = #(extensionFamily d remP U) := by
      rw [card_extensionFamily hCU fun P hP ↦ ⟨hadd'_sub P hP, hadd'_le P hP⟩, hrem_card]
      rw [show addP' = (L.powerset.erase L).image (fun Y ↦ insert v₂ (T ∪ Y)) from rfl,
        Finset.sum_image]
      · refine Finset.sum_congr rfl fun Y hY ↦ ?_
        have hYL : Y ⊆ L := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hY)
        have hv₂Y : v₂ ∉ Y := fun h ↦ hv₂L (hYL h)
        have hTY : Disjoint T Y := hTL.mono_right hYL
        rw [card_insert_union_of_disjoint hv₂T hv₂Y hTY, hT]
      · exact (insert_union_injOn hv₂L hTL).mono (Finset.coe_subset.mpr (Finset.erase_subset L _))
    rw [htop_ext, hadd'_ext]
  have hrem_le_star : #(extensionFamily d remP U) ≤ #(extensionFamily d starP U) :=
    Finset.card_le_card hExt_rem_sub
  have hUcard : #U = Fintype.card α - 2 * r - 2 := by
    simpa [U, hT, hL, Nat.two_mul] using card_disproofTail hv hv₁T hv₂T hv₁L hv₂L hTL
  rw [hadd_card, hstar_card, hUcard]
  omega

end DisproofCounting

end Papers.arxiv_2606_24776
