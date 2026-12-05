module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.GeneralizedCoverFree
public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Height

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Section 2: Minimal Counterexamples Under a Height Bound

This module builds on the canonical `PaperLib` union-closed and slice definitions
(`Finset.IsUnionClosed`, `Finset.memberFreq`, `Finset.memSlice`) to define empty-set-free
families, ground sets, avoidance slices, separating families, critical elements, frequency
deficits, empty-set adjunction, inclusion-chain height `H(ℱ)`, `h`-minimal counterexamples in
the empty-set-free normalization, maximal avoiding sets `C_a`, and two-coordinate cell counts
`N_{ij}^{xy}`. It then formalizes all results of Section 2 (together with the parity remarks) of
Chenxiao Tian's preprint (`arXiv:2608.25147`).

## Main declarations

- `IsEmptyFree`, `groundSet`, `avoidSlice`, `IsSeparating`, `criticalSet`, `deficit`,
  `adjoinEmpty`, `familyHeight`: core definitions for finite set families and their
  inclusion-chain height on `Finset.memSlice` and `Finset.memberFreq`.
- `IsHeightCounterexample`, `IsMinimalCounterexample`,
  `exists_isMinimalCounterexample_of_isHeightCounterexample`: counterexamples under a height
  bound and existence of minimal counterexamples on `Finset.IsUnionClosed` and
  `Finset.memberFreq`.
- `maxAvoiding`, `cellCount`: maximal avoiding sets `C_a` and two-coordinate cell
  counts `N_{ij}^{xy}`.
- `IsMinimalCounterexample.isSeparating`: every `h`-minimal counterexample is separating.
- `IsMinimalCounterexample.even_card`, `IsMinimalCounterexample.two_le_half_card`,
  `IsMinimalCounterexample.three_le_card_criticalSet`: minimal parity and at least three
  critical coordinates.
- `IsMinimalCounterexample.maxAvoiding_mem`,
  `IsMinimalCounterexample.maxAvoiding_ne_of_ne`,
  `IsMinimalCounterexample.mem_maxAvoiding_of_mem_criticalSet`,
  `maxAvoiding_ne_groundSet`: avoiding-set properties.
- `hu_staircase`: Hu's staircase lemma for separating union-closed families.
- `IsMinimalCounterexample.two_mul_card_groundSet_sub_one_le`,
  `IsMinimalCounterexample.four_mul_card_groundSet_sub_one_le_adjoinEmpty`: restricted
  minimal-counterexample lower bound `t ≥ 2n - 1` and classical form `|ℱ^+| ≥ 4n - 1`.
- `cellCount_false_false_eq_true_true`,
  `IsMinimalCounterexample.card_groundSet_sub_one_le_cellCount_true_true`,
  `IsMinimalCounterexample.cellCount_adjoinEmpty_false_false`: critical-pair parity
  `N_{00} = N_{11} ≥ n - 1` and the `ℱ^+` parity shift `N^+_{00} = N_{11} + 1`.

## Source correspondence

- Section 2, Lemma 2.1:
  `IsMinimalCounterexample.isSeparating`.
- Section 2.1, Lemma 2.2:
  `IsMinimalCounterexample.even_card`,
  `IsMinimalCounterexample.card_eq_two_mul_half`,
  `IsMinimalCounterexample.two_le_half_card`,
  `IsMinimalCounterexample.memberFreq_le_half_card`,
  `IsMinimalCounterexample.three_le_card_criticalSet`.
- Section 2.2, Equation and Lemma 2.3:
  `maxAvoiding`,
  `IsMinimalCounterexample.maxAvoiding_mem`,
  `notMem_maxAvoiding`,
  `subset_maxAvoiding`,
  `IsMinimalCounterexample.maxAvoiding_ne_of_ne`,
  `IsMinimalCounterexample.mem_maxAvoiding_of_mem_criticalSet`,
  `maxAvoiding_ne_groundSet`.
- Section 2.3, Lemma 2.4:
  `hu_staircase`.
- Section 2.3, Proposition 2.5:
  `IsMinimalCounterexample.two_mul_card_groundSet_sub_one_le`.
- Section 2.3, Remark 2.6:
  `IsMinimalCounterexample.four_mul_card_groundSet_sub_one_le_adjoinEmpty`.
- Section 2.4, Equation and Lemma 2.7:
  `cellCount`,
  `cellCount_false_false_eq_true_true`,
  `cellCount_true_false_eq_false_true`,
  `IsMinimalCounterexample.card_groundSet_sub_one_le_cellCount_true_true`.
- Section 2.4, Remark 2.8:
  `IsMinimalCounterexample.cellCount_adjoinEmpty_false_false`.

## Formalization Notes

None.
-/

public section

namespace Finset

export PaperLib.Finset (
  IsUnionClosed isUnionClosed_def isUnionClosed_iff
  isUnionClosed_empty isUnionClosed_singleton isUnionClosed_powerset isUnionClosed_univ
  isUnionClosed_insert_empty isUnionClosed_image_map_iff
  memberFreq memberFreq_def memberFreq_empty memberFreq_le_card memberFreq_pos_iff
  memberFreq_eq_zero_iff memberFreq_eq_zero_of_notMem_biUnion mem_biUnion_of_memberFreq_pos
  sum_memberFreq_eq_sum_card memberFreq_erase_empty memberFreq_insert_empty memberFreq_image_map
  HasAbundantElement hasAbundantElement_def hasAbundantElement_iff hasAbundantElement_iff_exists
  hasAbundantElement_iff_real hasAbundantElement_map_iff
  FranklUnionClosedFor franklUnionClosedFor_def franklUnionClosedFor_iff
  franklUnionClosedFor_iff_ne_singleton_empty franklUnionClosedFor_iff_real
)

end Finset

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

/-! ### 1. Basic set-family definitions and frequency helpers -/

section BasicDefs

/-- A finite set family `ℱ` is *empty-set-free* if every member of `ℱ` is nonempty. -/
@[expose] def IsEmptyFree (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, A.Nonempty

lemma isEmptyFree_def (ℱ : Finset (Finset α)) :
    IsEmptyFree ℱ ↔ ∀ A ∈ ℱ, A.Nonempty := by
  rfl

@[simp]
lemma isEmptyFree_iff_empty_notMem (ℱ : Finset (Finset α)) :
    IsEmptyFree ℱ ↔ ∅ ∉ ℱ := by
  refine ⟨fun h hem ↦ (h ∅ hem).ne_empty rfl, fun h A hA ↦ ?_⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact h hA

/-- The ground set `U = ⋃ ℱ` of a finite set family `ℱ`. -/
@[expose] def groundSet [DecidableEq α] (ℱ : Finset (Finset α)) : Finset α :=
  ℱ.biUnion id

lemma groundSet_def [DecidableEq α] (ℱ : Finset (Finset α)) :
    groundSet ℱ = ℱ.biUnion id := by
  rfl

@[simp]
lemma mem_groundSet_iff [DecidableEq α] {ℱ : Finset (Finset α)} {x : α} :
    x ∈ groundSet ℱ ↔ ∃ A ∈ ℱ, x ∈ A := by
  simp [groundSet]

lemma subset_groundSet_of_mem [DecidableEq α] {ℱ : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ ℱ) : A ⊆ groundSet ℱ :=
  fun _ hx ↦ mem_groundSet_iff.mpr ⟨A, hA, hx⟩

lemma groundSet_mono [DecidableEq α] {ℱ₁ ℱ₂ : Finset (Finset α)} (h : ℱ₁ ⊆ ℱ₂) :
    groundSet ℱ₁ ⊆ groundSet ℱ₂ :=
  fun _ hx ↦ by
    rcases mem_groundSet_iff.mp hx with ⟨A, hA, hxA⟩
    exact mem_groundSet_iff.mpr ⟨A, h hA, hxA⟩

lemma groundSet_nonempty_of_isEmptyFree [DecidableEq α] {ℱ : Finset (Finset α)}
    (hne : ℱ.Nonempty) (hef : IsEmptyFree ℱ) : (groundSet ℱ).Nonempty := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨x, hx⟩ := hef A hA
  exact ⟨x, mem_groundSet_iff.mpr ⟨A, hA, hx⟩⟩

/-- The avoidance slice `ℱ_{\bar{x}} = {A ∈ ℱ | x ∉ A}` of members of `ℱ` avoiding `x`. -/
@[expose] def avoidSlice [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  ℱ.filter (x ∉ ·)

lemma avoidSlice_def [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    avoidSlice ℱ x = ℱ.filter (x ∉ ·) := by
  rfl

@[simp]
lemma mem_avoidSlice_iff [DecidableEq α] {ℱ : Finset (Finset α)} {x : α} {A : Finset α} :
    A ∈ avoidSlice ℱ x ↔ A ∈ ℱ ∧ x ∉ A := by
  simp [avoidSlice]

lemma avoidSlice_subset [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    avoidSlice ℱ x ⊆ ℱ :=
  filter_subset _ _

lemma memberFreq_eq_card_memSlice [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    ℱ.memberFreq x = #(ℱ.memSlice x) := by
  rw [Finset.memberFreq_def, Finset.memSlice_def]

lemma memberFreq_add_card_avoidSlice [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    ℱ.memberFreq x + #(avoidSlice ℱ x) = #ℱ := by
  simpa [Finset.memberFreq_def, avoidSlice_def] using
    (card_filter_add_card_filter_not (s := ℱ) (p := fun A : Finset α ↦ x ∈ A))

lemma memberFreq_mono [DecidableEq α] {ℱ₁ ℱ₂ : Finset (Finset α)} (h : ℱ₁ ⊆ ℱ₂) (x : α) :
    ℱ₁.memberFreq x ≤ ℱ₂.memberFreq x := by
  rw [Finset.memberFreq_def, Finset.memberFreq_def]
  exact card_le_card (filter_subset_filter _ h)

/-- A finite set family `ℱ` is *separating* if distinct elements of its ground set have
distinct occurrence slices `ℱ_x ≠ ℱ_y`. -/
@[expose] def IsSeparating [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  ∀ x ∈ groundSet ℱ, ∀ y ∈ groundSet ℱ, x ≠ y → ℱ.memSlice x ≠ ℱ.memSlice y

lemma isSeparating_def [DecidableEq α] (ℱ : Finset (Finset α)) :
    IsSeparating ℱ ↔
      ∀ x ∈ groundSet ℱ, ∀ y ∈ groundSet ℱ, x ≠ y → ℱ.memSlice x ≠ ℱ.memSlice y := by
  rfl

/-- The critical set `K = {x ∈ U | 2 * f(x) = |ℱ|}` of elements attaining half-family
frequency. -/
@[expose] def criticalSet [DecidableEq α] (ℱ : Finset (Finset α)) : Finset α :=
  (groundSet ℱ).filter (fun x ↦ 2 * ℱ.memberFreq x = #ℱ)

lemma criticalSet_def [DecidableEq α] (ℱ : Finset (Finset α)) :
    criticalSet ℱ = (groundSet ℱ).filter (fun x ↦ 2 * ℱ.memberFreq x = #ℱ) := by
  rfl

@[simp]
lemma mem_criticalSet_iff [DecidableEq α] {ℱ : Finset (Finset α)} {x : α} :
    x ∈ criticalSet ℱ ↔ x ∈ groundSet ℱ ∧ 2 * ℱ.memberFreq x = #ℱ := by
  simp [criticalSet]

lemma mem_criticalSet_iff_of_card_eq_two_mul [DecidableEq α] {ℱ : Finset (Finset α)} {t : ℕ}
    (ht : #ℱ = 2 * t) (htpos : 0 < t) {x : α} :
    x ∈ criticalSet ℱ ↔ ℱ.memberFreq x = t := by
  rw [mem_criticalSet_iff, ht, groundSet_def]
  exact ⟨fun h ↦ by omega, fun h ↦ ⟨Finset.memberFreq_pos_iff.mp (by omega), by omega⟩⟩

lemma criticalSet_subset_groundSet [DecidableEq α] (ℱ : Finset (Finset α)) :
    criticalSet ℱ ⊆ groundSet ℱ :=
  filter_subset _ _

/-- The frequency deficit `δ_x = ⌊|ℱ|/2⌋ - f(x)` of an element `x` in `ℱ`. -/
@[expose] def deficit [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) : ℕ :=
  #ℱ / 2 - ℱ.memberFreq x

lemma deficit_def [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    deficit ℱ x = #ℱ / 2 - ℱ.memberFreq x := by
  rfl

lemma deficit_eq_of_card_eq_two_mul [DecidableEq α] {ℱ : Finset (Finset α)} {t : ℕ}
    (ht : #ℱ = 2 * t) (x : α) : deficit ℱ x = t - ℱ.memberFreq x := by
  rw [deficit, ht, Nat.mul_div_cancel_left _ (by omega)]

lemma memberFreq_add_deficit_eq_half_card [DecidableEq α] {ℱ : Finset (Finset α)} {x : α}
    (h : ℱ.memberFreq x ≤ #ℱ / 2) : ℱ.memberFreq x + deficit ℱ x = #ℱ / 2 := by
  rw [deficit]; omega

lemma deficit_eq_zero_iff [DecidableEq α] {ℱ : Finset (Finset α)} {x : α}
    (h : ℱ.memberFreq x ≤ #ℱ / 2) : deficit ℱ x = 0 ↔ ℱ.memberFreq x = #ℱ / 2 := by
  rw [deficit]; omega

/-- The empty-set adjunction `ℱ^+ = insert ∅ ℱ`. -/
@[expose] def adjoinEmpty [DecidableEq α] (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  insert ∅ ℱ

lemma adjoinEmpty_def [DecidableEq α] (ℱ : Finset (Finset α)) :
    adjoinEmpty ℱ = insert ∅ ℱ := by
  rfl

@[simp]
lemma mem_adjoinEmpty_iff [DecidableEq α] {ℱ : Finset (Finset α)} {A : Finset α} :
    A ∈ adjoinEmpty ℱ ↔ A = ∅ ∨ A ∈ ℱ := by
  simp [adjoinEmpty]

lemma card_adjoinEmpty [DecidableEq α] {ℱ : Finset (Finset α)} (h : ∅ ∉ ℱ) :
    #(adjoinEmpty ℱ) = #ℱ + 1 := by
  simp [adjoinEmpty, h]

@[simp]
lemma groundSet_adjoinEmpty [DecidableEq α] (ℱ : Finset (Finset α)) :
    groundSet (adjoinEmpty ℱ) = groundSet ℱ := by
  ext x; simp [groundSet, adjoinEmpty]

@[simp]
lemma memSlice_adjoinEmpty [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    (adjoinEmpty ℱ).memSlice x = ℱ.memSlice x := by
  ext A
  simp only [Finset.mem_memSlice, mem_adjoinEmpty_iff]
  exact ⟨fun ⟨hA, hx⟩ ↦ ⟨hA.resolve_left (fun h ↦ by simp [h] at hx), hx⟩,
    fun ⟨hA, hx⟩ ↦ ⟨Or.inr hA, hx⟩⟩

@[simp]
lemma memberFreq_adjoinEmpty [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    (adjoinEmpty ℱ).memberFreq x = ℱ.memberFreq x := by
  rw [adjoinEmpty_def, Finset.memberFreq_insert_empty]

end BasicDefs

/-! ### 2. Auxiliary preservation lemmas for `Finset.IsUnionClosed` and `IsSeparating` -/

section UnionClosedHelpers

variable [DecidableEq α]

lemma isUnionClosed_adjoinEmpty {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed) :
    (adjoinEmpty ℱ).IsUnionClosed :=
  hℱ.insert_empty

lemma isSeparating_adjoinEmpty {ℱ : Finset (Finset α)} (hsep : IsSeparating ℱ) :
    IsSeparating (adjoinEmpty ℱ) := by
  intro x hx y hy hxy
  rw [groundSet_adjoinEmpty] at hx hy
  rw [memSlice_adjoinEmpty, memSlice_adjoinEmpty]
  exact hsep x hx y hy hxy

lemma isUnionClosed_erase_minimal {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed)
    {A₀ : Finset α} (hmin : ∀ B ∈ ℱ, ¬ B ⊂ A₀) :
    (ℱ.erase A₀).IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB
  rw [mem_erase] at hA hB ⊢
  refine ⟨fun hAB ↦ hmin A hA.2 (Finset.ssubset_iff_subset_ne.mpr ⟨hAB ▸ subset_union_left, hA.1⟩),
    hℱ.union_mem hA.2 hB.2⟩

lemma isUnionClosed_erase_minimal_containing {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed)
    {x : α} {Aₓ : Finset α} (hx : x ∈ Aₓ) (hmin : ∀ B ∈ ℱ, x ∈ B → ¬ B ⊂ Aₓ) :
    (ℱ.erase Aₓ).IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB
  rw [mem_erase] at hA hB ⊢
  refine ⟨fun hAB ↦ ?_, hℱ.union_mem hA.2 hB.2⟩
  rcases mem_union.mp (hAB ▸ hx) with hxA | hxB
  · exact hmin A hA.2 hxA (Finset.ssubset_iff_subset_ne.mpr ⟨hAB ▸ subset_union_left, hA.1⟩)
  · exact hmin B hB.2 hxB (Finset.ssubset_iff_subset_ne.mpr ⟨hAB ▸ subset_union_right, hB.1⟩)

lemma isUnionClosed_avoidSlice {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed) (x : α) :
    (avoidSlice ℱ x).IsUnionClosed := by
  rw [avoidSlice_def]
  exact hℱ.filter_notMem x

end UnionClosedHelpers

/-! ### 3. Inclusion-chain height `H(ℱ)` -/

section FamilyHeight

/-- The inclusion-chain height `H(ℱ)` of a finite set family `ℱ`: the largest number of
members in a strict inclusion chain `A₁ ⊂ A₂ ⊂ ⋯ ⊂ Aₛ` in `ℱ`. -/
noncomputable def familyHeight (ℱ : Finset (Finset α)) : ℕ :=
  ((ℱ : Set (Finset α)).chainHeight (· ⊂ ·)).toNat

lemma familyHeight_def (ℱ : Finset (Finset α)) :
    familyHeight ℱ = ((ℱ : Set (Finset α)).chainHeight (· ⊂ ·)).toNat := by
  rfl

lemma coe_familyHeight_eq_chainHeight (ℱ : Finset (Finset α)) :
    (familyHeight ℱ : ℕ∞) = (ℱ : Set (Finset α)).chainHeight (· ⊂ ·) := by
  rw [familyHeight]
  exact ENat.natCast_toNat (Set.chainHeight_ne_top_of_finite _ _ ℱ.finite_toSet)

private lemma isChain_ssubset_iff_exists_strictMono {k : ℕ} {ℱ : Finset (Finset α)} :
    (∃ t ⊆ (ℱ : Set (Finset α)), t.encard = k ∧ IsChain (· ⊂ ·) t) ↔
      ∃ c : Fin k → Finset α, StrictMono c ∧ ∀ i, c i ∈ ℱ := by
  constructor
  · rintro ⟨t, ht, hcard, hchain⟩
    have hfin : t.Finite := Set.finite_of_encard_eq_coe hcard
    let s : Finset (Finset α) := hfin.toFinset
    have hscard : #s = k := by
      have h1 : (s.card : ℕ∞) = (k : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        exact hcard
      exact Nat.cast_injective h1
    let _ : LinearOrder s :=
      { le := fun a b ↦ a.1 ⊆ b.1
        lt := fun a b ↦ a.1 ⊂ b.1
        le_refl := fun _ ↦ Subset.rfl
        le_trans := fun _ _ _ ↦ Subset.trans
        lt_iff_le_not_ge := fun _ _ ↦ ssubset_iff_subset_not_subset
        le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (Subset.antisymm h₁ h₂)
        le_total := fun a b ↦ by
          by_cases hab : a = b
          · left; subst hab; exact Subset.rfl
          · have ha : a.1 ∈ t := hfin.mem_toFinset.mp a.2
            have hb : b.1 ∈ t := hfin.mem_toFinset.mp b.2
            rcases hchain ha hb (fun h ↦ hab (Subtype.ext h)) with h | h
            · exact Or.inl h.subset
            · exact Or.inr h.subset
        toDecidableLE := fun a b ↦ Classical.propDecidable (a.1 ⊆ b.1) }
    let e : Fin k ≃o s :=
      Fintype.orderIsoFinOfCardEq (α := s) (by simpa [Fintype.card_coe] using hscard)
    exact ⟨fun i ↦ (e i).1, fun _ _ hij ↦ e.strictMono hij,
      fun i ↦ ht (hfin.mem_toFinset.mp (e i).2)⟩
  · rintro ⟨c, hc, hmem⟩
    refine ⟨Set.range c, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hmem i
    · rw [hc.injective.encard_range]; simp
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rcases lt_or_gt_of_ne (fun hij ↦ hne (congrArg c hij)) with hij | hij
      · exact Or.inl (hc hij)
      · exact Or.inr (hc hij)

lemma le_familyHeight_iff_exists_strictMono {ℱ : Finset (Finset α)} {k : ℕ} :
    k ≤ familyHeight ℱ ↔ ∃ c : Fin k → Finset α, StrictMono c ∧ ∀ i, c i ∈ ℱ := by
  rw [← isChain_ssubset_iff_exists_strictMono]
  constructor
  · intro hk
    have hk' : (k : ℕ∞) ≤ (ℱ : Set (Finset α)).chainHeight (· ⊂ ·) := by
      rw [← coe_familyHeight_eq_chainHeight]; exact Nat.cast_le.mpr hk
    exact Set.exists_isChain_of_le_chainHeight k hk'
  · rintro ⟨t, ht, hcard, hchain⟩
    have hle : (k : ℕ∞) ≤ (ℱ : Set (Finset α)).chainHeight (· ⊂ ·) :=
      hcard ▸ Set.encard_le_chainHeight_of_isChain _ _ ht hchain
    rw [← coe_familyHeight_eq_chainHeight] at hle
    exact Nat.cast_le.mp hle

lemma familyHeight_le_iff_not_exists_strictMono {ℱ : Finset (Finset α)} {h : ℕ} :
    familyHeight ℱ ≤ h ↔ ¬ ∃ c : Fin (h + 1) → Finset α, StrictMono c ∧ ∀ i, c i ∈ ℱ := by
  rw [← le_familyHeight_iff_exists_strictMono]; omega

lemma familyHeight_mono {ℱ₁ ℱ₂ : Finset (Finset α)} (h : ℱ₁ ⊆ ℱ₂) :
    familyHeight ℱ₁ ≤ familyHeight ℱ₂ := by
  have hle : (ℱ₁ : Set (Finset α)).chainHeight (· ⊂ ·) ≤
      (ℱ₂ : Set (Finset α)).chainHeight (· ⊂ ·) :=
    Set.chainHeight_mono (r := (· ⊂ ·)) (ℱ₁ : Set (Finset α)) (ℱ₂ : Set (Finset α))
      (coe_subset.mpr h)
  rw [← coe_familyHeight_eq_chainHeight, ← coe_familyHeight_eq_chainHeight] at hle
  exact Nat.cast_le.mp hle

lemma familyHeight_le_card (ℱ : Finset (Finset α)) :
    familyHeight ℱ ≤ #ℱ := by
  have hle : (ℱ : Set (Finset α)).chainHeight (· ⊂ ·) ≤ (ℱ : Set (Finset α)).encard :=
    Set.chainHeight_le_encard _ _
  rw [← coe_familyHeight_eq_chainHeight, Set.encard_coe_eq_coe_finsetCard] at hle
  exact Nat.cast_le.mp hle

@[simp]
lemma familyHeight_empty : familyHeight (∅ : Finset (Finset α)) = 0 := by
  simp [familyHeight]

lemma familyHeight_eq_zero_iff (ℱ : Finset (Finset α)) :
    familyHeight ℱ = 0 ↔ ℱ = ∅ := by
  have h : ((familyHeight ℱ : ℕ∞) = 0) ↔ (ℱ : Set (Finset α)) = ∅ := by
    rw [coe_familyHeight_eq_chainHeight]; exact Set.chainHeight_eq_zero_iff _ _
  simpa using h

lemma one_le_familyHeight_iff (ℱ : Finset (Finset α)) :
    1 ≤ familyHeight ℱ ↔ ℱ.Nonempty := by
  have h : (1 : ℕ∞) ≤ (familyHeight ℱ : ℕ∞) ↔ (ℱ : Set (Finset α)).Nonempty := by
    rw [coe_familyHeight_eq_chainHeight]; exact Set.one_le_chainHeight_iff _ _
  simpa using h

lemma familyHeight_adjoinEmpty [DecidableEq α] {ℱ : Finset (Finset α)} (h : ∅ ∉ ℱ) :
    familyHeight (adjoinEmpty ℱ) = familyHeight ℱ + 1 := by
  apply le_antisymm
  · rw [familyHeight_le_iff_not_exists_strictMono]
    rintro ⟨c, hc, hmem⟩
    have hc' : ∀ i : Fin (familyHeight ℱ + 1), c i.succ ∈ ℱ := fun i ↦
      (mem_adjoinEmpty_iff.mp (hmem i.succ)).resolve_left fun heq ↦ by
        have hlt := hc (Fin.succ_pos i); rw [heq] at hlt; exact not_ssubset_empty _ hlt
    have hcontra : familyHeight ℱ + 1 ≤ familyHeight ℱ :=
      le_familyHeight_iff_exists_strictMono.mpr
        ⟨fun i ↦ c i.succ, fun _ _ hij ↦ hc (Fin.succ_lt_succ_iff.mpr hij), hc'⟩
    omega
  · rw [le_familyHeight_iff_exists_strictMono]
    obtain ⟨c, hc, hmem⟩ := le_familyHeight_iff_exists_strictMono.mp (le_refl (familyHeight ℱ))
    refine ⟨Fin.cases ∅ c, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' =>
          simpa using empty_ssubset.mpr
            (nonempty_iff_ne_empty.mpr fun heq ↦ h (heq ▸ hmem j'))
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
        | succ j' => simpa using hc (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => simp [adjoinEmpty]
      | succ i' => simpa [mem_adjoinEmpty_iff] using Or.inr (hmem i')

lemma familyHeight_erase_empty [DecidableEq α] {ℱ : Finset (Finset α)} (h : ∅ ∈ ℱ) :
    familyHeight (ℱ.erase ∅) + 1 = familyHeight ℱ := by
  have h1 : adjoinEmpty (ℱ.erase ∅) = ℱ := by rw [adjoinEmpty, insert_erase h]
  have h2 := familyHeight_adjoinEmpty (ℱ := ℱ.erase ∅) (notMem_erase ∅ ℱ)
  rw [h1] at h2
  exact h2.symm

/-- Extending chains in a subfamily `𝒢 ⊆ ℱ` upward by a fixed chain `d` of length `m` lying
strictly above every member of `𝒢` bounds `familyHeight 𝒢 + m ≤ familyHeight ℱ`. -/
lemma familyHeight_add_le_of_chain_above {𝒢 ℱ : Finset (Finset α)} {m : ℕ}
    (hsub : 𝒢 ⊆ ℱ) (d : Fin m → Finset α) (hd : StrictMono d) (hdmem : ∀ j, d j ∈ ℱ)
    (habove : ∀ A ∈ 𝒢, ∀ j, A ⊂ d j) :
    familyHeight 𝒢 + m ≤ familyHeight ℱ := by
  rw [le_familyHeight_iff_exists_strictMono]
  obtain ⟨c, hc, hcmem⟩ := le_familyHeight_iff_exists_strictMono.mp (le_refl (familyHeight 𝒢))
  let f : Fin (familyHeight 𝒢 + m) → Finset α := fun i ↦
    if hi : i.val < familyHeight 𝒢 then c ⟨i.val, hi⟩
    else d ⟨i.val - familyHeight 𝒢, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hi : i.val < familyHeight 𝒢 <;> by_cases hj : j.val < familyHeight 𝒢
    · simp only [f, hi, hj, ↓reduceDIte]
      exact hc (by rw [Fin.lt_def]; exact hij')
    · simp only [f, hi, hj, ↓reduceDIte]
      exact habove _ (hcmem _) _
    · omega
    · simp only [f, hi, hj, ↓reduceDIte]
      exact hd (by rw [Fin.lt_def]; dsimp; omega)
  · intro i
    by_cases hi : i.val < familyHeight 𝒢
    · simp only [f, hi, ↓reduceDIte]; exact hsub (hcmem _)
    · simp only [f, hi, ↓reduceDIte]; exact hdmem _

/-- Deleting a coordinate `p` from every member of a union-closed family `ℱ` does not increase
inclusion-chain height. -/
lemma familyHeight_image_erase_le [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsUnionClosed) (p : α) :
    familyHeight (ℱ.image (fun A ↦ A.erase p)) ≤ familyHeight ℱ := by
  let k := familyHeight (ℱ.image (fun A ↦ A.erase p))
  obtain ⟨c, hc, hcmem⟩ := le_familyHeight_iff_exists_strictMono.mp (le_refl k)
  choose g hgmem hgerase using fun i : Fin k ↦ mem_image.mp (hcmem i)
  let b : Fin k → Finset α := fun i ↦ (univ.filter (fun j : Fin k ↦ j ≤ i)).biUnion g
  have hbmem : ∀ i : Fin k, b i ∈ ℱ := fun i ↦ by
    have hsub : (univ.filter (fun j : Fin k ↦ j ≤ i)).image g ⊆ ℱ := by
      intro A hA; rcases mem_image.mp hA with ⟨j, _, rfl⟩; exact hgmem j
    have hne : ((univ.filter (fun j : Fin k ↦ j ≤ i)).image g).Nonempty :=
      ⟨g i, mem_image.mpr ⟨i, by simp, rfl⟩⟩
    have hbi := hℱ.biUnion_mem hne hsub
    have hbeq : b i = ((univ.filter (fun j : Fin k ↦ j ≤ i)).image g).biUnion id := by
      ext x; simp [b]
    exact hbeq ▸ hbi
  have hberase : ∀ i : Fin k, (b i).erase p = c i := fun i ↦ by
    ext x
    simp only [mem_erase, b, mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hxp, j, hji, hxj⟩ ↦ ?_, fun hxi ↦ ?_⟩
    · have hx' : x ∈ (g j).erase p := mem_erase.mpr ⟨hxp, hxj⟩
      rw [hgerase j] at hx'
      exact hc.monotone hji hx'
    · rw [← hgerase i] at hxi
      rcases mem_erase.mp hxi with ⟨hxp, hxi'⟩
      exact ⟨hxp, i, le_refl i, hxi'⟩
  have hbmono : StrictMono b := fun i j hij ↦ by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · simp only [b, mem_biUnion, mem_filter, mem_univ, true_and] at hx ⊢
      rcases hx with ⟨r, hri, hxr⟩
      exact ⟨r, hri.trans hij.le, hxr⟩
    · have h1 : (b i).erase p = (b j).erase p := congrArg (fun s ↦ s.erase p) heq
      rw [hberase i, hberase j] at h1
      exact (hc hij).ne h1
  exact le_familyHeight_iff_exists_strictMono.mpr ⟨b, hbmono, hbmem⟩

end FamilyHeight

/-! ### 4. Height-bounded and minimal counterexamples -/

section Counterexamples

variable [DecidableEq α]

/-- A finite set family `ℱ` is an *`h`-height counterexample* (in the empty-set-free
normalization of Frankl's conjecture) if `ℱ` is nonempty, empty-set-free, union-closed,
has inclusion-chain height at most `h`, and every ground-set element has frequency at most
`|ℱ| / 2` (i.e. `2 * f(x) ≤ |ℱ|`). -/
@[expose] def IsHeightCounterexample (h : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ℱ.IsUnionClosed ∧ ℱ.Nonempty ∧ IsEmptyFree ℱ ∧ familyHeight ℱ ≤ h ∧
    ∀ x ∈ groundSet ℱ, 2 * ℱ.memberFreq x ≤ #ℱ

lemma isHeightCounterexample_def (h : ℕ) (ℱ : Finset (Finset α)) :
    IsHeightCounterexample h ℱ ↔
      ℱ.IsUnionClosed ∧ ℱ.Nonempty ∧ IsEmptyFree ℱ ∧ familyHeight ℱ ≤ h ∧
        ∀ x ∈ groundSet ℱ, 2 * ℱ.memberFreq x ≤ #ℱ := by
  rfl

/-- An *`h`-minimal counterexample* is an `h`-height counterexample minimizing first the
cardinality `|ℱ|` and, subject to that, the ground-set size `|⋃ ℱ|`. -/
@[expose] def IsMinimalCounterexample (h : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  IsHeightCounterexample h ℱ ∧
    ∀ ℱ' : Finset (Finset α), IsHeightCounterexample h ℱ' →
      #ℱ ≤ #ℱ' ∧ (#ℱ' = #ℱ → #(groundSet ℱ) ≤ #(groundSet ℱ'))

lemma isMinimalCounterexample_def (h : ℕ) (ℱ : Finset (Finset α)) :
    IsMinimalCounterexample h ℱ ↔
      IsHeightCounterexample h ℱ ∧
        ∀ ℱ' : Finset (Finset α), IsHeightCounterexample h ℱ' →
          #ℱ ≤ #ℱ' ∧ (#ℱ' = #ℱ → #(groundSet ℱ) ≤ #(groundSet ℱ')) := by
  rfl

/-- If an `h`-height counterexample exists, then an `h`-minimal counterexample exists. -/
theorem exists_isMinimalCounterexample_of_isHeightCounterexample {h : ℕ}
    {ℱ₀ : Finset (Finset α)} (hℱ₀ : IsHeightCounterexample h ℱ₀) :
    ∃ ℱ : Finset (Finset α), IsMinimalCounterexample h ℱ := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ ℱ : Finset (Finset α), IsHeightCounterexample h ℱ ∧ #ℱ = m
  have hP : ∃ m, P m := ⟨#ℱ₀, ℱ₀, hℱ₀, rfl⟩
  let m₀ := Nat.find hP
  obtain ⟨ℱ₁, hℱ₁, hcard₁⟩ := Nat.find_spec hP
  let Q : ℕ → Prop := fun n ↦
    ∃ ℱ : Finset (Finset α), IsHeightCounterexample h ℱ ∧ #ℱ = m₀ ∧ #(groundSet ℱ) = n
  have hQ : ∃ n, Q n := ⟨#(groundSet ℱ₁), ℱ₁, hℱ₁, hcard₁, rfl⟩
  obtain ⟨ℱ, hℱ, hcard, hground⟩ := Nat.find_spec hQ
  refine ⟨ℱ, hℱ, fun ℱ' hℱ' ↦ ⟨?_, fun heq ↦ ?_⟩⟩
  · rw [hcard]; exact Nat.find_min' hP ⟨ℱ', hℱ', rfl⟩
  · rw [hground]; exact Nat.find_min' hQ ⟨ℱ', hℱ', heq.trans hcard, rfl⟩

lemma IsMinimalCounterexample.isHeightCounterexample {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : IsHeightCounterexample h ℱ := hmin.1

lemma IsMinimalCounterexample.isUnionClosed {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : ℱ.IsUnionClosed := hmin.1.1

lemma IsMinimalCounterexample.nonempty {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : ℱ.Nonempty := hmin.1.2.1

lemma IsMinimalCounterexample.isEmptyFree {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : IsEmptyFree ℱ := hmin.1.2.2.1

lemma IsMinimalCounterexample.familyHeight_le {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : familyHeight ℱ ≤ h := hmin.1.2.2.2.1

lemma IsMinimalCounterexample.two_mul_memberFreq_le {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) (x : α) : 2 * ℱ.memberFreq x ≤ #ℱ := by
  by_cases hx : x ∈ groundSet ℱ
  · exact hmin.1.2.2.2.2 x hx
  · rw [Finset.memberFreq_eq_zero_of_notMem_biUnion hx]; omega

lemma IsMinimalCounterexample.exists_two_mul_memberFreq_gt_of_card_lt {h : ℕ}
    {ℱ ℱ' : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ)
    (huc : ℱ'.IsUnionClosed) (hne : ℱ'.Nonempty)
    (hef : IsEmptyFree ℱ') (hh : familyHeight ℱ' ≤ h) (hlt : #ℱ' < #ℱ) :
    ∃ x ∈ groundSet ℱ', #ℱ' < 2 * ℱ'.memberFreq x := by
  by_contra hno
  push Not at hno
  have hle := (hmin.2 ℱ' ⟨huc, hne, hef, hh, hno⟩).1
  omega

end Counterexamples

/-! ### 5. Maximal avoiding sets and two-coordinate cell counts -/

section AvoidingAndCells

variable [DecidableEq α]

/-- The union `C_a = ⋃ {A ∈ ℱ | a ∉ A}` of all members of `ℱ` avoiding `a`. -/
@[expose] def maxAvoiding (ℱ : Finset (Finset α)) (a : α) : Finset α :=
  (avoidSlice ℱ a).biUnion id

lemma maxAvoiding_def (ℱ : Finset (Finset α)) (a : α) :
    maxAvoiding ℱ a = (avoidSlice ℱ a).biUnion id := by
  rfl

lemma mem_maxAvoiding_iff {ℱ : Finset (Finset α)} {a x : α} :
    x ∈ maxAvoiding ℱ a ↔ ∃ A ∈ ℱ, a ∉ A ∧ x ∈ A := by
  simp only [maxAvoiding, mem_biUnion, mem_avoidSlice_iff, id_eq, and_assoc]

lemma notMem_maxAvoiding (ℱ : Finset (Finset α)) (a : α) :
    a ∉ maxAvoiding ℱ a := by
  simp [mem_maxAvoiding_iff]

lemma subset_maxAvoiding {ℱ : Finset (Finset α)} {a : α} {A : Finset α}
    (hA : A ∈ ℱ) (ha : a ∉ A) : A ⊆ maxAvoiding ℱ a :=
  fun _ hx ↦ mem_maxAvoiding_iff.mpr ⟨A, hA, ha, hx⟩

lemma maxAvoiding_subset_groundSet (ℱ : Finset (Finset α)) (a : α) :
    maxAvoiding ℱ a ⊆ groundSet ℱ :=
  fun _ hx ↦ by
    rcases mem_maxAvoiding_iff.mp hx with ⟨A, hA, _, hxA⟩
    exact mem_groundSet_iff.mpr ⟨A, hA, hxA⟩

lemma maxAvoiding_mem_of_avoidSlice_nonempty {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed)
    {a : α} (hne : (avoidSlice ℱ a).Nonempty) :
    maxAvoiding ℱ a ∈ ℱ :=
  hℱ.biUnion_mem hne (avoidSlice_subset ℱ a)

/-- For every `a ∈ ⋃ ℱ`, `C_a ≠ ⋃ ℱ`. -/
lemma maxAvoiding_ne_groundSet {ℱ : Finset (Finset α)} {a : α} (ha : a ∈ groundSet ℱ) :
    maxAvoiding ℱ a ≠ groundSet ℱ :=
  fun heq ↦ notMem_maxAvoiding ℱ a (heq ▸ ha)

/-- The two-coordinate cell count `N_{ij}^{xy} = |{A ∈ ℱ | 1_{x ∈ A} = i, 1_{y ∈ A} = j}|`
with Boolean indicators `ix, iy : Bool`. -/
@[expose] def cellCount (ℱ : Finset (Finset α)) (x y : α) (ix iy : Bool) : ℕ :=
  #(ℱ.filter (fun A ↦ decide (x ∈ A) = ix ∧ decide (y ∈ A) = iy))

lemma cellCount_def (ℱ : Finset (Finset α)) (x y : α) (ix iy : Bool) :
    cellCount ℱ x y ix iy =
      #(ℱ.filter (fun A ↦ decide (x ∈ A) = ix ∧ decide (y ∈ A) = iy)) := by
  rfl

lemma cellCount_false_false_eq_card_filter (ℱ : Finset (Finset α)) (x y : α) :
    cellCount ℱ x y false false = #(ℱ.filter (fun A ↦ x ∉ A ∧ y ∉ A)) := by
  simp [cellCount]

lemma cellCount_true_true_eq_card_filter (ℱ : Finset (Finset α)) (x y : α) :
    cellCount ℱ x y true true = #(ℱ.filter (fun A ↦ x ∈ A ∧ y ∈ A)) := by
  simp [cellCount]

lemma cellCount_true_false_add_true_true (ℱ : Finset (Finset α)) (x y : α) :
    cellCount ℱ x y true false + cellCount ℱ x y true true = ℱ.memberFreq x := by
  have h := card_filter_add_card_filter_not (s := ℱ.memSlice x) (p := fun A : Finset α ↦ y ∈ A)
  have h1 : (ℱ.memSlice x).filter (fun A ↦ y ∈ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = true ∧ decide (y ∈ A) = true) := by
    ext A; simp only [mem_filter, Finset.mem_memSlice, decide_eq_true_eq]; tauto
  have h2 : (ℱ.memSlice x).filter (fun A ↦ y ∉ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = true ∧ decide (y ∈ A) = false) := by
    ext A; simp only [mem_filter, Finset.mem_memSlice, decide_eq_true_eq,
      decide_eq_false_iff_not]
    tauto
  rw [h1, h2] at h
  rw [cellCount, cellCount, memberFreq_eq_card_memSlice]
  omega

lemma cellCount_false_true_add_true_true (ℱ : Finset (Finset α)) (x y : α) :
    cellCount ℱ x y false true + cellCount ℱ x y true true = ℱ.memberFreq y := by
  have h := card_filter_add_card_filter_not (s := ℱ.memSlice y) (p := fun A : Finset α ↦ x ∈ A)
  have h1 : (ℱ.memSlice y).filter (fun A ↦ x ∈ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = true ∧ decide (y ∈ A) = true) := by
    ext A; simp only [mem_filter, Finset.mem_memSlice, decide_eq_true_eq]; tauto
  have h2 : (ℱ.memSlice y).filter (fun A ↦ x ∉ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = false ∧ decide (y ∈ A) = true) := by
    ext A; simp only [mem_filter, Finset.mem_memSlice, decide_eq_true_eq,
      decide_eq_false_iff_not]
    tauto
  rw [h1, h2] at h
  rw [cellCount, cellCount, memberFreq_eq_card_memSlice]
  omega

lemma cellCount_false_false_add_false_true (ℱ : Finset (Finset α)) (x y : α) :
    cellCount ℱ x y false false + cellCount ℱ x y false true = #(avoidSlice ℱ x) := by
  have h := card_filter_add_card_filter_not (s := avoidSlice ℱ x) (p := fun A : Finset α ↦ y ∈ A)
  have h1 : (avoidSlice ℱ x).filter (fun A ↦ y ∈ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = false ∧ decide (y ∈ A) = true) := by
    ext A; simp only [mem_filter, mem_avoidSlice_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    tauto
  have h2 : (avoidSlice ℱ x).filter (fun A ↦ y ∉ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = false ∧ decide (y ∈ A) = false) := by
    ext A; simp only [mem_filter, mem_avoidSlice_iff, decide_eq_false_iff_not]; tauto
  rw [h1, h2] at h; rw [cellCount, cellCount]; omega

lemma cellCount_sum_eq_card (ℱ : Finset (Finset α)) (x y : α) :
    cellCount ℱ x y false false + cellCount ℱ x y false true +
      cellCount ℱ x y true false + cellCount ℱ x y true true = #ℱ := by
  have h1 := cellCount_true_false_add_true_true ℱ x y
  have h2 := cellCount_false_false_add_false_true ℱ x y
  have h3 := memberFreq_add_card_avoidSlice ℱ x
  omega

end AvoidingAndCells

/-! ### 6. Section 2: Separating reduction, parity, critical elements, and avoiding sets -/

/-- Every nonempty finite set family has an inclusion-minimal member. -/
private lemma exists_minimal_mem {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) :
    ∃ A₀ ∈ ℱ, ∀ B ∈ ℱ, ¬ B ⊂ A₀ := by
  obtain ⟨A₀, hA₀, hmin⟩ := ℱ.exists_min_image card hne
  exact ⟨A₀, hA₀, fun B hB hBA ↦ by have := card_lt_card hBA; have := hmin B hB; omega⟩

section Section2Core

variable [DecidableEq α]

/-- **Separating reduction**: every `h`-minimal counterexample is separating. -/
theorem IsMinimalCounterexample.isSeparating {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : IsSeparating ℱ := by
  intro x _ y hy hxy heq
  let ℱ' : Finset (Finset α) := ℱ.image (fun A ↦ A.erase y)
  have hxy_iff : ∀ A ∈ ℱ, x ∈ A ↔ y ∈ A := fun A hA ↦ by
    have hmem : A ∈ ℱ.memSlice x ↔ A ∈ ℱ.memSlice y := by rw [heq]
    simpa [Finset.mem_memSlice, hA] using hmem
  have hinj : Set.InjOn (fun A : Finset α ↦ A.erase y) (ℱ : Set (Finset α)) := by
    intro A hA B hB hAB
    dsimp only at hAB
    ext z
    by_cases hzy : z = y
    · subst hzy
      rw [← hxy_iff A hA, ← hxy_iff B hB]
      have h1 : x ∈ A.erase z ↔ x ∈ B.erase z := by rw [hAB]
      simpa [mem_erase, hxy] using h1
    · have h1 : z ∈ A.erase y ↔ z ∈ B.erase y := by rw [hAB]
      simpa [mem_erase, hzy] using h1
  have hcard' : #ℱ' = #ℱ := card_image_of_injOn hinj
  have hef' : IsEmptyFree ℱ' := fun B hB ↦ by
    rcases mem_image.mp hB with ⟨A, hA, rfl⟩
    obtain ⟨z, hzA⟩ := hmin.isEmptyFree A hA
    by_cases hzy : z = y
    · subst hzy; exact ⟨x, mem_erase.mpr ⟨hxy, (hxy_iff A hA).mpr hzA⟩⟩
    · exact ⟨z, mem_erase.mpr ⟨hzy, hzA⟩⟩
  have hfreq' : ∀ z ∈ groundSet ℱ', 2 * ℱ'.memberFreq z ≤ #ℱ' := fun z hz ↦ by
    have hzy : z ≠ y := by
      rcases mem_groundSet_iff.mp hz with ⟨B, hB, hzB⟩
      rcases mem_image.mp hB with ⟨A, _, rfl⟩
      exact (mem_erase.mp hzB).1
    have hslice : ℱ'.memSlice z = (ℱ.memSlice z).image (fun A ↦ A.erase y) := by
      ext B; simp only [Finset.mem_memSlice, mem_image, ℱ']
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨A, hA, rfl⟩, hzB⟩
        exact ⟨A, ⟨hA, (mem_erase.mp hzB).2⟩, rfl⟩
      · rintro ⟨A, ⟨hA, hzA⟩, rfl⟩
        exact ⟨⟨A, hA, rfl⟩, mem_erase.mpr ⟨hzy, hzA⟩⟩
    have hfreq_eq : ℱ'.memberFreq z = ℱ.memberFreq z := by
      rw [memberFreq_eq_card_memSlice, memberFreq_eq_card_memSlice, hslice,
        card_image_of_injOn (hinj.mono (by simp [Finset.memSlice_subset]))]
    rw [hfreq_eq, hcard']
    exact hmin.two_mul_memberFreq_le z
  have hce' : IsHeightCounterexample h ℱ' :=
    ⟨hmin.isUnionClosed.image_erase y, hmin.nonempty.image _, hef',
      (familyHeight_image_erase_le hmin.isUnionClosed y).trans hmin.familyHeight_le, hfreq'⟩
  have hground_le : #(groundSet ℱ) ≤ #(groundSet ℱ') := (hmin.2 ℱ' hce').2 hcard'
  have hground_ssub : groundSet ℱ' ⊂ groundSet ℱ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun hge ↦ ?_⟩
    · rcases mem_groundSet_iff.mp hz with ⟨B, hB, hzB⟩
      rcases mem_image.mp hB with ⟨A, hA, rfl⟩
      exact mem_groundSet_iff.mpr ⟨A, hA, (mem_erase.mp hzB).2⟩
    · rcases mem_groundSet_iff.mp (hge ▸ hy) with ⟨B, hB, hyB⟩
      rcases mem_image.mp hB with ⟨A, _, rfl⟩
      exact notMem_erase y A hyB
  have hground_lt : #(groundSet ℱ') < #(groundSet ℱ) := card_lt_card hground_ssub
  omega

/-- **Minimal parity**: every `h`-minimal counterexample has even cardinality `|ℱ| = 2t`. -/
theorem IsMinimalCounterexample.even_card {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : Even #ℱ := by
  rw [even_iff_two_dvd]
  by_contra hodd
  obtain ⟨A₀, hA₀, hAmin⟩ := exists_minimal_mem hmin.nonempty
  have hcard_gt1 : 1 < #ℱ := by
    by_contra hle
    have hpos : 0 < #ℱ := card_pos.mpr hmin.nonempty
    have h1 : #ℱ = 1 := by omega
    obtain ⟨x, hx⟩ := hmin.isEmptyFree A₀ hA₀
    have hle1 : ℱ.memberFreq x ≤ 1 := h1 ▸ Finset.memberFreq_le_card ℱ x
    have hfx_pos : 0 < ℱ.memberFreq x :=
      Finset.memberFreq_pos_iff.mpr (mem_groundSet_iff.mpr ⟨A₀, hA₀, hx⟩)
    have hbound := hmin.two_mul_memberFreq_le x
    omega
  let ℱ' := ℱ.erase A₀
  have hcard' : #ℱ' = #ℱ - 1 := card_erase_of_mem hA₀
  have hfreq' : ∀ x ∈ groundSet ℱ', 2 * ℱ'.memberFreq x ≤ #ℱ' := fun x _ ↦ by
    have hle1 : ℱ'.memberFreq x ≤ ℱ.memberFreq x := memberFreq_mono (erase_subset _ _) x
    have hle2 : 2 * ℱ.memberFreq x ≤ #ℱ := hmin.two_mul_memberFreq_le x
    omega
  have hle := (hmin.2 ℱ' ⟨isUnionClosed_erase_minimal hmin.isUnionClosed hAmin,
    card_pos.mp (by omega), fun B hB ↦ hmin.isEmptyFree B (erase_subset _ _ hB),
    (familyHeight_mono (erase_subset _ _)).trans hmin.familyHeight_le, hfreq'⟩).1
  omega

/-- An `h`-minimal counterexample has `#ℱ = 2 * (#ℱ / 2)`. -/
lemma IsMinimalCounterexample.card_eq_two_mul_half {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : #ℱ = 2 * (#ℱ / 2) := by
  obtain ⟨t, ht⟩ := hmin.even_card; omega

/-- An `h`-minimal counterexample has half-cardinality at least two (`2 ≤ #ℱ / 2`). -/
lemma IsMinimalCounterexample.two_le_half_card {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : 2 ≤ #ℱ / 2 := by
  have hpos : 0 < #ℱ := card_pos.mpr hmin.nonempty
  have heven := hmin.card_eq_two_mul_half
  by_contra hlt
  have hcard2 : #ℱ = 2 := by omega
  obtain ⟨A, B, _, hℱeq⟩ := card_eq_two.mp hcard2
  have hA : A ∈ ℱ := hℱeq ▸ mem_insert_self A {B}
  have hB : B ∈ ℱ := hℱeq ▸ mem_insert_of_mem (mem_singleton_self B)
  have hU : A ∪ B ∈ ℱ := hmin.isUnionClosed.union_mem hA hB
  rw [hℱeq] at hU
  have hdom : ∀ {C D : Finset α}, C ∈ ℱ → D ∈ ℱ → C ⊆ D → ℱ = {C, D} → False := by
    intro C D hC _ hCD hEq
    obtain ⟨x, hx⟩ := hmin.isEmptyFree C hC
    have hslice : ℱ.memSlice x = ℱ := by
      ext E; simp only [Finset.mem_memSlice, and_iff_left_iff_imp, hEq, mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact hx
      · exact hCD hx
    have hfx : ℱ.memberFreq x = 2 := by rw [memberFreq_eq_card_memSlice, hslice, hcard2]
    have := hmin.two_mul_memberFreq_le x
    omega
  rcases mem_insert.mp hU with hUA | hUB
  · exact hdom hB hA (hUA ▸ subset_union_right) (by rw [hℱeq, pair_comm])
  · exact hdom hA hB ((mem_singleton.mp hUB) ▸ subset_union_left) hℱeq

/-- Every element has frequency at most `#ℱ / 2` in an `h`-minimal counterexample. -/
lemma IsMinimalCounterexample.memberFreq_le_half_card {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) (x : α) : ℱ.memberFreq x ≤ #ℱ / 2 := by
  have := hmin.two_mul_memberFreq_le x; omega

/-- Removing two members from `ℱ` whose deletion preserves union-closure produces a critical
element that belonged to neither deleted member. -/
private lemma exists_critical_avoiding_pair {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) {A B : Finset α}
    (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hAB : A ≠ B)
    (huc : ((ℱ.erase A).erase B).IsUnionClosed) :
    ∃ z ∈ criticalSet ℱ, z ∉ A ∧ z ∉ B := by
  have ht2 : 2 ≤ #ℱ / 2 := hmin.two_le_half_card
  have hcard : #ℱ = 2 * (#ℱ / 2) := hmin.card_eq_two_mul_half
  let ℱ' := (ℱ.erase A).erase B
  have hB' : B ∈ ℱ.erase A := mem_erase.mpr ⟨hAB.symm, hB⟩
  have hcard' : #ℱ' = #ℱ - 2 := by
    rw [show ℱ' = (ℱ.erase A).erase B from rfl, card_erase_of_mem hB', card_erase_of_mem hA]; omega
  have hsub : ℱ' ⊆ ℱ := (erase_subset _ _).trans (erase_subset _ _)
  have hne' : ℱ'.Nonempty := card_pos.mp (by rw [hcard']; omega)
  have hlt' : #ℱ' < #ℱ := by rw [hcard']; omega
  obtain ⟨z, _, hgt⟩ := hmin.exists_two_mul_memberFreq_gt_of_card_lt huc hne'
    (fun C hC ↦ hmin.isEmptyFree C (hsub hC))
    ((familyHeight_mono hsub).trans hmin.familyHeight_le) hlt'
  have hfz_le : ℱ.memberFreq z ≤ #ℱ / 2 := hmin.memberFreq_le_half_card z
  have hmono : ℱ'.memberFreq z ≤ ℱ.memberFreq z := memberFreq_mono hsub z
  have hfz_eq : ℱ.memberFreq z = #ℱ / 2 := by
    change ℱ'.memberFreq z ≤ ℱ.memberFreq z at hmono
    dsimp [ℱ'] at hgt hmono
    rw [hcard'] at hgt
    omega
  have hnotMem : ∀ C ∈ ℱ, C ∉ ℱ' → z ∉ C := fun C hC hCnot hzC ↦ by
    have hss : ℱ'.memSlice z ⊆ (ℱ.memSlice z).erase C := fun D hD ↦ by
      rw [Finset.mem_memSlice] at hD
      exact mem_erase.mpr ⟨fun heq ↦ hCnot (heq ▸ hD.1), Finset.mem_memSlice.mpr ⟨hsub hD.1, hD.2⟩⟩
    have hle := card_le_card hss
    rw [card_erase_of_mem (Finset.mem_memSlice.mpr ⟨hC, hzC⟩),
      ← memberFreq_eq_card_memSlice, ← memberFreq_eq_card_memSlice] at hle
    dsimp [ℱ'] at hgt hle
    rw [hcard'] at hgt
    omega
  refine ⟨z, (mem_criticalSet_iff_of_card_eq_two_mul hcard (by omega)).mpr hfz_eq,
    hnotMem A hA (fun h ↦ (mem_erase.mp (mem_erase.mp h).2).1 rfl),
    hnotMem B hB (fun h ↦ (mem_erase.mp h).1 rfl)⟩

/-- **Three critical coordinates**: every `h`-minimal counterexample has at least three
critical elements (elements of frequency `|ℱ| / 2`). -/
theorem IsMinimalCounterexample.three_le_card_criticalSet {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) : 3 ≤ #(criticalSet ℱ) := by
  have ht2 : 2 ≤ #ℱ / 2 := hmin.two_le_half_card
  have hcard : #ℱ = 2 * (#ℱ / 2) := hmin.card_eq_two_mul_half
  obtain ⟨A₀, hA₀, hA₀min⟩ := exists_minimal_mem hmin.nonempty
  have huc1 : (ℱ.erase A₀).IsUnionClosed :=
    isUnionClosed_erase_minimal hmin.isUnionClosed hA₀min
  have hcard1 : #(ℱ.erase A₀) = #ℱ - 1 := card_erase_of_mem hA₀
  obtain ⟨x, _, hx_gt⟩ := hmin.exists_two_mul_memberFreq_gt_of_card_lt huc1
    (card_pos.mp (by omega))
    (fun B hB ↦ hmin.isEmptyFree B (erase_subset _ _ hB))
    ((familyHeight_mono (erase_subset _ _)).trans hmin.familyHeight_le) (by omega)
  have hfx_le : ℱ.memberFreq x ≤ #ℱ / 2 := hmin.memberFreq_le_half_card x
  have hfx_mono : (ℱ.erase A₀).memberFreq x ≤ ℱ.memberFreq x := memberFreq_mono (erase_subset _ _) x
  have hfx_eq : ℱ.memberFreq x = #ℱ / 2 := by omega
  have hxK : x ∈ criticalSet ℱ :=
    (mem_criticalSet_iff_of_card_eq_two_mul hcard (by omega)).mpr hfx_eq
  have hxA₀ : x ∉ A₀ := fun hxA₀ ↦ by
    have hss : (ℱ.erase A₀).memSlice x ⊆ (ℱ.memSlice x).erase A₀ := fun C hC ↦ by
      rw [Finset.mem_memSlice, mem_erase] at hC
      exact mem_erase.mpr ⟨hC.1.1, Finset.mem_memSlice.mpr ⟨hC.1.2, hC.2⟩⟩
    have hle := card_le_card hss
    rw [card_erase_of_mem (Finset.mem_memSlice.mpr ⟨hA₀, hxA₀⟩),
      ← memberFreq_eq_card_memSlice, ← memberFreq_eq_card_memSlice] at hle
    omega
  obtain ⟨Aₓ, hAₓ_mem, hAₓ_min⟩ :=
    exists_minimal_mem (card_pos.mp (by rw [← memberFreq_eq_card_memSlice]; omega) :
      (ℱ.memSlice x).Nonempty)
  rcases Finset.mem_memSlice.mp hAₓ_mem with ⟨hAₓ, hxAₓ⟩
  have huc2 : ((ℱ.erase A₀).erase Aₓ).IsUnionClosed :=
    isUnionClosed_erase_minimal_containing huc1 hxAₓ
      (fun B hB hxB ↦ hAₓ_min B (Finset.mem_memSlice.mpr ⟨erase_subset _ _ hB, hxB⟩))
  obtain ⟨y, hyK, _, hyAₓ⟩ :=
    exists_critical_avoiding_pair hmin hA₀ hAₓ (fun heq ↦ hxA₀ (heq ▸ hxAₓ)) huc2
  have hfy_eq : ℱ.memberFreq y = #ℱ / 2 :=
    (mem_criticalSet_iff_of_card_eq_two_mul hcard (by omega)).mp hyK
  obtain ⟨A_y, hAy_mem, hAy_min⟩ :=
    exists_minimal_mem (card_pos.mp (by rw [← memberFreq_eq_card_memSlice]; omega) :
      (ℱ.memSlice y).Nonempty)
  rcases Finset.mem_memSlice.mp hAy_mem with ⟨hAy, hyAy⟩
  have huc3 : ((ℱ.erase Aₓ).erase A_y).IsUnionClosed :=
    isUnionClosed_erase_minimal_containing
      (isUnionClosed_erase_minimal_containing hmin.isUnionClosed hxAₓ
        (fun B hB hxB ↦ hAₓ_min B (Finset.mem_memSlice.mpr ⟨hB, hxB⟩)))
      hyAy (fun B hB hyB ↦ hAy_min B (Finset.mem_memSlice.mpr ⟨erase_subset _ _ hB, hyB⟩))
  obtain ⟨z, hzK, hzAₓ, hzAy⟩ :=
    exists_critical_avoiding_pair hmin hAₓ hAy (fun heq ↦ hyAₓ (heq ▸ hyAy)) huc3
  have hxy : x ≠ y := fun heq ↦ hyAₓ (heq ▸ hxAₓ)
  have hxz : x ≠ z := fun heq ↦ hzAₓ (heq ▸ hxAₓ)
  have hyz : y ≠ z := fun heq ↦ hzAy (heq ▸ hyAy)
  have hsub3 : ({x, y, z} : Finset α) ⊆ criticalSet ℱ := fun w hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard3 : #({x, y, z} : Finset α) = 3 := by
    rw [card_insert_of_notMem (by simp [hxy, hxz]), card_insert_of_notMem (by simp [hyz]),
      card_singleton]
  exact hcard3 ▸ card_le_card hsub3

/-- For an `h`-minimal counterexample, `C_a ∈ ℱ` for every `a : α`. -/
theorem IsMinimalCounterexample.maxAvoiding_mem {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) (a : α) :
    maxAvoiding ℱ a ∈ ℱ := by
  have hne : (avoidSlice ℱ a).Nonempty := by
    rw [← card_pos]
    have := memberFreq_add_card_avoidSlice ℱ a
    have := hmin.memberFreq_le_half_card a
    have := hmin.card_eq_two_mul_half
    have := hmin.two_le_half_card
    omega
  exact maxAvoiding_mem_of_avoidSlice_nonempty hmin.isUnionClosed hne

/-- Distinct ground-set elements have distinct maximal avoiding sets `C_a ≠ C_b`. -/
theorem IsMinimalCounterexample.maxAvoiding_ne_of_ne {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) {a b : α}
    (ha : a ∈ groundSet ℱ) (hb : b ∈ groundSet ℱ) (hab : a ≠ b) :
    maxAvoiding ℱ a ≠ maxAvoiding ℱ b := by
  intro heq
  apply hmin.isSeparating a ha b hb hab
  ext A; simp only [Finset.mem_memSlice]
  refine ⟨fun ⟨hA, haA⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, hbA⟩ ↦ ⟨hA, ?_⟩⟩
  · by_contra hbA
    have haCb : a ∈ maxAvoiding ℱ b := subset_maxAvoiding hA hbA haA
    rw [← heq] at haCb
    exact notMem_maxAvoiding ℱ a haCb
  · by_contra haA
    have hbCa : b ∈ maxAvoiding ℱ a := subset_maxAvoiding hA haA hbA
    rw [heq] at hbCa
    exact notMem_maxAvoiding ℱ b hbCa

/-- Every critical element `x ∈ K` belongs to `C_a` for every ground-set element `a ≠ x`. -/
theorem IsMinimalCounterexample.mem_maxAvoiding_of_mem_criticalSet {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) {x a : α}
    (hx : x ∈ criticalSet ℱ) (ha : a ∈ groundSet ℱ) (hax : a ≠ x) :
    x ∈ maxAvoiding ℱ a := by
  by_contra hxCa
  have hsub : ℱ.memSlice x ⊆ ℱ.memSlice a := fun A hA ↦ by
    rw [Finset.mem_memSlice] at hA ⊢
    refine ⟨hA.1, ?_⟩
    by_contra haA
    exact hxCa (subset_maxAvoiding hA.1 haA hA.2)
  have hle : ℱ.memberFreq x ≤ ℱ.memberFreq a := by
    rw [memberFreq_eq_card_memSlice, memberFreq_eq_card_memSlice]
    exact card_le_card hsub
  have hfa : ℱ.memberFreq a ≤ #ℱ / 2 := hmin.memberFreq_le_half_card a
  have hfx2 := (mem_criticalSet_iff.mp hx).2
  have hcard := hmin.card_eq_two_mul_half
  have heq : ℱ.memSlice x = ℱ.memSlice a :=
    eq_of_subset_of_card_le hsub (by
      rw [← memberFreq_eq_card_memSlice, ← memberFreq_eq_card_memSlice]; omega)
  exact hmin.isSeparating x (criticalSet_subset_groundSet ℱ hx) a ha hax.symm heq

end Section2Core

/-! ### 7. Section 2.3: Hu's staircase lemma and the Lo Faro–Hu lower bound -/

section HuStaircaseAndBound

variable [DecidableEq α]

/-- **Hu staircase lemma**: let `𝒜` be a finite separating union-closed family on `U` of size
`n ≥ 1`, indexed by `u : Fin n ≃ U` in nondecreasing order of `𝒜`-frequency, and let
`𝒮 = {U, C_{u_0}, ..., C_{u_{n-2}}}`. Then `𝒮 ⊆ 𝒜`, `#𝒮 = n`, every member of `𝒮` contains
`u_{n-1}`, and for every subfamily `ℬ ⊆ 𝒜` whose members all avoid `u_{n-1}` and which contains
at least one nonempty set, there exists `a ∈ U` (`a ≠ u_{n-1}`) of maximum `ℬ`-frequency occurring
in exactly `n - 1` members of `𝒮`. -/
theorem hu_staircase {𝒜 : Finset (Finset α)} (huc : 𝒜.IsUnionClosed) (hsep : IsSeparating 𝒜)
    {n : ℕ} (hn : 1 ≤ n) (u : Fin n ≃ groundSet 𝒜)
    (hmono : Monotone (fun i : Fin n ↦ 𝒜.memberFreq (u i).1)) :
    let last : Fin n := ⟨n - 1, by omega⟩
    let 𝒮 : Finset (Finset α) :=
      insert (groundSet 𝒜)
        ((univ.filter (fun i : Fin n ↦ i.val + 1 < n)).image
          (fun i ↦ maxAvoiding 𝒜 (u i).1))
    𝒮 ⊆ 𝒜 ∧ #𝒮 = n ∧ (∀ S ∈ 𝒮, (u last).1 ∈ S) ∧
      ∀ ℬ : Finset (Finset α), ℬ ⊆ 𝒜 →
        (∀ B ∈ ℬ, (u last).1 ∉ B) →
        (∃ B ∈ ℬ, B.Nonempty) →
        ∃ a ∈ groundSet 𝒜, a ≠ (u last).1 ∧
          (∀ b, ℬ.memberFreq b ≤ ℬ.memberFreq a) ∧ #(𝒮.filter (a ∈ ·)) = n - 1 := by
  intro last 𝒮
  have hmem_above : ∀ i j : Fin n, i < j → (u j).1 ∈ maxAvoiding 𝒜 (u i).1 := by
    intro i j hij
    by_contra hnot
    have hsub : 𝒜.memSlice (u j).1 ⊆ 𝒜.memSlice (u i).1 := fun A hA ↦ by
      rw [Finset.mem_memSlice] at hA ⊢
      refine ⟨hA.1, ?_⟩
      by_contra hui
      exact hnot (subset_maxAvoiding hA.1 hui hA.2)
    have hle1 : 𝒜.memberFreq (u j).1 ≤ 𝒜.memberFreq (u i).1 := by
      rw [memberFreq_eq_card_memSlice, memberFreq_eq_card_memSlice]
      exact card_le_card hsub
    have hle2 : 𝒜.memberFreq (u i).1 ≤ 𝒜.memberFreq (u j).1 := hmono hij.le
    have heq : 𝒜.memSlice (u j).1 = 𝒜.memSlice (u i).1 :=
      eq_of_subset_of_card_le hsub (by
        rw [← memberFreq_eq_card_memSlice, ← memberFreq_eq_card_memSlice]; omega)
    exact hsep (u j).1 (u j).2 (u i).1 (u i).2
      (fun h ↦ hij.ne' (u.injective (Subtype.ext h))) heq
  have hAne : 𝒜.Nonempty := by
    obtain ⟨A, hA, _⟩ := mem_groundSet_iff.mp (u last).2; exact ⟨A, hA⟩
  have h𝒮_sub : 𝒮 ⊆ 𝒜 := fun S hS ↦ by
    simp only [𝒮, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hS
    rcases hS with rfl | ⟨i, _, rfl⟩
    · exact huc.biUnion_self_mem hAne
    · rcases mem_maxAvoiding_iff.mp
        (hmem_above i last (by rw [Fin.lt_def]; dsimp [last]; omega)) with ⟨A, hA, hui, _⟩
      exact maxAvoiding_mem_of_avoidSlice_nonempty huc ⟨A, mem_avoidSlice_iff.mpr ⟨hA, hui⟩⟩
  have hinit_inj : Set.InjOn (fun i : Fin n ↦ maxAvoiding 𝒜 (u i).1)
      ((univ.filter (fun i : Fin n ↦ i.val + 1 < n) : Finset (Fin n)) : Set (Fin n)) := by
    intro i _ j _ hij
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact notMem_maxAvoiding 𝒜 (u j).1 (hij ▸ hmem_above i j hlt)
    · exact notMem_maxAvoiding 𝒜 (u i).1 (hij.symm ▸ hmem_above j i hlt)
  have hU_notMem : groundSet 𝒜 ∉
      (univ.filter (fun i : Fin n ↦ i.val + 1 < n)).image (fun i ↦ maxAvoiding 𝒜 (u i).1) := by
    simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
    exact fun i _ heq ↦ notMem_maxAvoiding 𝒜 (u i).1 (heq.symm ▸ (u i).2)
  have hfilter_card : #(univ.filter (fun i : Fin n ↦ i.val + 1 < n)) = n - 1 := by
    have hcompl : univ.filter (fun i : Fin n ↦ i.val + 1 < n) = univ.erase last := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      refine ⟨fun hi heq ↦ ?_, fun hne ↦ ?_⟩
      · have hval : i.val = n - 1 := congrArg Fin.val heq
        omega
      · have hval : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega
    rw [hcompl, card_erase_of_mem (mem_univ last), card_univ, Fintype.card_fin]
  have h𝒮_card : #𝒮 = n := by
    rw [show 𝒮 = insert (groundSet 𝒜) _ from rfl, card_insert_of_notMem hU_notMem,
      card_image_of_injOn hinit_inj, hfilter_card]; omega
  have hlast_mem : ∀ S ∈ 𝒮, (u last).1 ∈ S := fun S hS ↦ by
    simp only [𝒮, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hS
    rcases hS with rfl | ⟨i, _, rfl⟩
    · exact (u last).2
    · exact hmem_above i last (by rw [Fin.lt_def]; dsimp [last]; omega)
  refine ⟨h𝒮_sub, h𝒮_card, hlast_mem, ?_⟩
  intro ℬ hℬsub hℬavoid ⟨B₀, hB₀, ⟨x₀, hx₀⟩⟩
  have hstep : ∀ i : Fin n, i.val + 1 < n →
      #(𝒮.filter ((u i).1 ∈ ·)) = n - 1 ∨
        ∃ j : Fin n, i < j ∧ j.val + 1 < n ∧ 𝒜.memSlice (u i).1 ⊆ 𝒜.memSlice (u j).1 := by
    intro i hi
    let Ci := maxAvoiding 𝒜 (u i).1
    have hCi_mem : Ci ∈ 𝒮 := by
      simp only [𝒮, mem_insert, mem_image, mem_filter, mem_univ, true_and]
      exact Or.inr ⟨i, hi, rfl⟩
    by_cases hall : ∀ j : Fin n, j.val + 1 < n → i < j → (u i).1 ∈ maxAvoiding 𝒜 (u j).1
    · left
      have hfilt : 𝒮.filter ((u i).1 ∈ ·) = 𝒮.erase Ci := by
        ext S; simp only [mem_filter, mem_erase]
        refine ⟨fun ⟨hS, huiS⟩ ↦ ⟨fun heq ↦ notMem_maxAvoiding 𝒜 (u i).1 ?_, hS⟩,
          fun ⟨hSCi, hS⟩ ↦ ⟨hS, ?_⟩⟩
        · subst heq; exact huiS
        · simp only [𝒮, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hS
          rcases hS with rfl | ⟨j, hj, rfl⟩
          · exact (u i).2
          · rcases lt_or_gt_of_ne (fun heq : i = j ↦ hSCi (by simp [Ci, heq])) with hlt | hlt
            · exact hall j hj hlt
            · exact hmem_above j i hlt
      rw [hfilt, card_erase_of_mem hCi_mem, h𝒮_card]
    · right
      push Not at hall
      obtain ⟨j, hj, hij, hnotmem⟩ := hall
      refine ⟨j, hij, hj, fun A hA ↦ ?_⟩
      rw [Finset.mem_memSlice] at hA ⊢
      refine ⟨hA.1, ?_⟩
      by_contra huj
      exact hnotmem (subset_maxAvoiding hA.1 huj hA.2)
  have hterm : ∀ d : ℕ, ∀ i : Fin n, i.val + 1 < n → n - 1 - i.val ≤ d →
      ∃ k : Fin n, k.val + 1 < n ∧ 𝒜.memSlice (u i).1 ⊆ 𝒜.memSlice (u k).1 ∧
        #(𝒮.filter ((u k).1 ∈ ·)) = n - 1 := by
    intro d
    induction d with
    | zero => intro i hi hle; omega
    | succ d ih =>
      intro i hi hle
      rcases hstep i hi with hdone | ⟨j, hij, hj, hdom⟩
      · exact ⟨i, hi, Subset.rfl, hdone⟩
      · have hij_val : i.val < j.val := hij
        obtain ⟨k, hk, hdom2, hdone⟩ := ih j hj (by omega)
        exact ⟨k, hk, hdom.trans hdom2, hdone⟩
  obtain ⟨a₀, ha₀U, ha₀max⟩ :=
    (groundSet 𝒜).exists_max_image (fun b ↦ ℬ.memberFreq b) ⟨(u last).1, (u last).2⟩
  have ha₀_pos : 0 < ℬ.memberFreq a₀ := by
    have hx₀_pos : 0 < ℬ.memberFreq x₀ :=
      Finset.memberFreq_pos_iff.mpr (mem_groundSet_iff.mpr ⟨B₀, hB₀, hx₀⟩)
    have := ha₀max x₀ (mem_groundSet_iff.mpr ⟨B₀, hℬsub hB₀, hx₀⟩)
    omega
  have ha₀_ne_last : a₀ ≠ (u last).1 := fun heq ↦ by
    rw [heq] at ha₀_pos
    obtain ⟨B, hB, hlastB⟩ := mem_groundSet_iff.mp (Finset.memberFreq_pos_iff.mp ha₀_pos)
    exact hℬavoid B hB hlastB
  let i₀ : Fin n := u.symm ⟨a₀, ha₀U⟩
  have hi₀_eq : (u i₀).1 = a₀ := by simp [i₀]
  have hi₀_lt : i₀.val + 1 < n := by
    have hne : i₀ ≠ last := fun heq ↦ ha₀_ne_last (by rw [← hi₀_eq, heq])
    have : i₀.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
    omega
  obtain ⟨k, hk, hdom, h𝒮k⟩ := hterm n i₀ hi₀_lt (by omega)
  have hℬdom : ℬ.memberFreq a₀ ≤ ℬ.memberFreq (u k).1 := by
    rw [← hi₀_eq, memberFreq_eq_card_memSlice, memberFreq_eq_card_memSlice]
    refine card_le_card fun B hB ↦ ?_
    rw [Finset.mem_memSlice] at hB ⊢
    exact ⟨hB.1, (Finset.mem_memSlice.mp (hdom (Finset.mem_memSlice.mpr ⟨hℬsub hB.1, hB.2⟩))).2⟩
  refine ⟨(u k).1, (u k).2, fun heq ↦ ?_, fun b ↦ ?_, h𝒮k⟩
  · have hval : k.val = n - 1 := congrArg Fin.val (u.injective (Subtype.ext heq))
    omega
  · by_cases hb : b ∈ groundSet 𝒜
    · exact (ha₀max b hb).trans hℬdom
    · rw [Finset.memberFreq_eq_zero_of_notMem_biUnion (fun h ↦ hb (groundSet_mono hℬsub h))]
      exact Nat.zero_le _

/-- **Restricted minimal-counterexample lower bound**: if `ℱ` is an `h`-minimal counterexample,
then `2 * |⋃ ℱ| - 1 ≤ |ℱ| / 2`. -/
theorem IsMinimalCounterexample.two_mul_card_groundSet_sub_one_le {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) :
    2 * #(groundSet ℱ) - 1 ≤ #ℱ / 2 := by
  have hcard : #ℱ = 2 * (#ℱ / 2) := hmin.card_eq_two_mul_half
  have ht2 : 2 ≤ #ℱ / 2 := hmin.two_le_half_card
  have hn3 : 3 ≤ #(groundSet ℱ) := hmin.three_le_card_criticalSet.trans
    (card_le_card (criticalSet_subset_groundSet ℱ))
  let 𝒜 := adjoinEmpty ℱ
  have hcardU : Fintype.card (groundSet 𝒜) = #(groundSet ℱ) := by
    rw [Fintype.card_coe, groundSet_adjoinEmpty]
  let e₀ : Fin #(groundSet ℱ) ≃ groundSet 𝒜 := (Fintype.equivFinOfCardEq hcardU).symm
  let σ : Equiv.Perm (Fin #(groundSet ℱ)) := Tuple.sort (fun i ↦ 𝒜.memberFreq (e₀ i).1)
  let u : Fin #(groundSet ℱ) ≃ groundSet 𝒜 := σ.trans e₀
  have hmono : Monotone (fun i : Fin #(groundSet ℱ) ↦ 𝒜.memberFreq (u i).1) :=
    Tuple.monotone_sort (fun i ↦ 𝒜.memberFreq (e₀ i).1)
  let last : Fin #(groundSet ℱ) := ⟨#(groundSet ℱ) - 1, by omega⟩
  have hlast_freq : ℱ.memberFreq (u last).1 = #ℱ / 2 := by
    have hKpos : 0 < #(criticalSet ℱ) := by
      have := hmin.three_le_card_criticalSet; omega
    obtain ⟨x₀, hx₀K⟩ := card_pos.mp hKpos
    have hx₀U : x₀ ∈ groundSet 𝒜 := by
      rw [groundSet_adjoinEmpty]; exact criticalSet_subset_groundSet ℱ hx₀K
    let ix₀ : Fin #(groundSet ℱ) := u.symm ⟨x₀, hx₀U⟩
    have hle1 : 𝒜.memberFreq (u ix₀).1 ≤ 𝒜.memberFreq (u last).1 :=
      hmono (by rw [Fin.le_def]; dsimp [last]; omega)
    have hfx₀ : 𝒜.memberFreq (u ix₀).1 = #ℱ / 2 := by
      have : (u ix₀).1 = x₀ := by simp [ix₀]
      rw [this, memberFreq_adjoinEmpty]
      exact (mem_criticalSet_iff_of_card_eq_two_mul hcard (by omega)).mp hx₀K
    have hle2 : ℱ.memberFreq (u last).1 ≤ #ℱ / 2 := hmin.memberFreq_le_half_card _
    have hlast_eq : 𝒜.memberFreq (u last).1 = ℱ.memberFreq (u last).1 :=
      memberFreq_adjoinEmpty ℱ _
    omega
  obtain ⟨h𝒮_sub, _, hlast_mem, hstair⟩ :=
    hu_staircase (isUnionClosed_adjoinEmpty hmin.isUnionClosed)
      (isSeparating_adjoinEmpty hmin.isSeparating) (by omega) u hmono
  let ℬ := avoidSlice 𝒜 (u last).1
  let ℬ₀ := avoidSlice ℱ (u last).1
  have hℬ_card : #ℬ₀ = #ℱ / 2 := by
    have hsum := memberFreq_add_card_avoidSlice ℱ (u last).1
    change ℱ.memberFreq (u last).1 + #ℬ₀ = #ℱ at hsum
    omega
  have hℬ₀_ne : ℬ₀.Nonempty := card_pos.mp (by omega)
  have hℬ_has_ne : ∃ B ∈ ℬ, B.Nonempty := by
    obtain ⟨B, hB⟩ := hℬ₀_ne
    rw [mem_avoidSlice_iff] at hB
    exact ⟨B, mem_avoidSlice_iff.mpr ⟨mem_adjoinEmpty_iff.mpr (Or.inr hB.1), hB.2⟩,
      hmin.isEmptyFree B hB.1⟩
  obtain ⟨a, _, _, ha_max, ha_𝒮⟩ :=
    hstair ℬ (avoidSlice_subset _ _) (fun B hB ↦ (mem_avoidSlice_iff.mp hB).2) hℬ_has_ne
  have hℬ_lt : #ℬ₀ < #ℱ := by rw [hℬ_card]; omega
  obtain ⟨b, _, hb_gt⟩ := hmin.exists_two_mul_memberFreq_gt_of_card_lt
    (isUnionClosed_avoidSlice hmin.isUnionClosed _) hℬ₀_ne
    (fun B hB ↦ hmin.isEmptyFree B (avoidSlice_subset _ _ hB))
    ((familyHeight_mono (avoidSlice_subset _ _)).trans hmin.familyHeight_le) hℬ_lt
  have hℬ_eq : ℬ = adjoinEmpty ℬ₀ := by
    ext A; simp only [ℬ, ℬ₀, 𝒜, mem_avoidSlice_iff, mem_adjoinEmpty_iff]
    exact ⟨fun ⟨hA, hnot⟩ ↦ hA.imp id (fun h ↦ ⟨h, hnot⟩),
      fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ notMem_empty _⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
  have hℬ_freq_b : ℬ.memberFreq b = ℬ₀.memberFreq b := by rw [hℬ_eq, memberFreq_adjoinEmpty]
  have ha_ℬ_gt : #ℱ / 2 < 2 * ℬ.memberFreq a := by
    have := ha_max b
    rw [hℬ_freq_b, hℬ_card] at *
    omega
  let 𝒮 : Finset (Finset α) :=
    insert (groundSet 𝒜)
      ((univ.filter (fun i : Fin #(groundSet ℱ) ↦ i.val + 1 < #(groundSet ℱ))).image
        (fun i ↦ maxAvoiding 𝒜 (u i).1))
  have hdisj : Disjoint (ℬ.memSlice a) (𝒮.filter (a ∈ ·)) := by
    rw [disjoint_left]
    intro A hA1 hA2
    exact (mem_avoidSlice_iff.mp (Finset.mem_memSlice.mp hA1).1).2
      (hlast_mem A (mem_filter.mp hA2).1)
  have hunion_sub : ℬ.memSlice a ∪ 𝒮.filter (a ∈ ·) ⊆ 𝒜.memSlice a := fun A hA ↦ by
    rw [Finset.mem_memSlice]
    rcases mem_union.mp hA with hA1 | hA2
    · rw [Finset.mem_memSlice] at hA1; exact ⟨avoidSlice_subset _ _ hA1.1, hA1.2⟩
    · rw [mem_filter] at hA2; exact ⟨h𝒮_sub hA2.1, hA2.2⟩
  have hcard_union : ℬ.memberFreq a + (#(groundSet ℱ) - 1) ≤ 𝒜.memberFreq a := by
    have hle := card_le_card hunion_sub
    rw [card_union_of_disjoint hdisj, ha_𝒮, ← memberFreq_eq_card_memSlice,
      ← memberFreq_eq_card_memSlice] at hle
    exact hle
  have hfa_le : 𝒜.memberFreq a ≤ #ℱ / 2 := by
    rw [memberFreq_adjoinEmpty]; exact hmin.memberFreq_le_half_card a
  omega

/-- **Classical form of the lower bound**: in the standard convention `ℱ^+ = insert ∅ ℱ`,
`|ℱ^+| ≥ 4 * |⋃ ℱ| - 1`. -/
theorem IsMinimalCounterexample.four_mul_card_groundSet_sub_one_le_adjoinEmpty {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) :
    4 * #(groundSet ℱ) - 1 ≤ #(adjoinEmpty ℱ) := by
  have := hmin.two_mul_card_groundSet_sub_one_le
  have := hmin.card_eq_two_mul_half
  have := card_adjoinEmpty ((isEmptyFree_iff_empty_notMem ℱ).mp hmin.isEmptyFree)
  have : 3 ≤ #(groundSet ℱ) := hmin.three_le_card_criticalSet.trans
    (card_le_card (criticalSet_subset_groundSet ℱ))
  omega

end HuStaircaseAndBound

/-! ### 8. Section 2.4: Two-coordinate parity identity and `ℱ^+` parity shift -/

section PairParity

variable [DecidableEq α]

/-- **Critical-pair parity (`N_{00} = N_{11}`)**: for any two critical elements `x, y ∈ K`,
the double-avoidance cell and the double-containment cell have equal cardinality. -/
theorem cellCount_false_false_eq_true_true (ℱ : Finset (Finset α)) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) :
    cellCount ℱ x y false false = cellCount ℱ x y true true := by
  have := cellCount_sum_eq_card ℱ x y
  have := cellCount_true_false_add_true_true ℱ x y
  have := cellCount_false_true_add_true_true ℱ x y
  have := (mem_criticalSet_iff.mp hx).2
  have := (mem_criticalSet_iff.mp hy).2
  omega

/-- For any two critical elements `x, y ∈ K`, the two mixed cells have equal cardinality
`N_{10} = N_{01}`. -/
theorem cellCount_true_false_eq_false_true (ℱ : Finset (Finset α)) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) :
    cellCount ℱ x y true false = cellCount ℱ x y false true := by
  have := cellCount_true_false_add_true_true ℱ x y
  have := cellCount_false_true_add_true_true ℱ x y
  have := (mem_criticalSet_iff.mp hx).2
  have := (mem_criticalSet_iff.mp hy).2
  omega

/-- **Critical-pair lower bound (`N_{11} ≥ n - 1`)**: for distinct critical elements `x, y ∈ K`,
the `n - 1` sets `⋃ ℱ` and `C_a` (`a ∈ (⋃ ℱ) \ {x, y}`) are distinct members containing both
`x` and `y`. -/
theorem IsMinimalCounterexample.card_groundSet_sub_one_le_cellCount_true_true {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    #(groundSet ℱ) - 1 ≤ cellCount ℱ x y true true := by
  let rest : Finset α := ((groundSet ℱ).erase x).erase y
  let 𝒯 : Finset (Finset α) := insert (groundSet ℱ) (rest.image (fun a ↦ maxAvoiding ℱ a))
  have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
  have hyU : y ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hy
  have hrest_card : #rest = #(groundSet ℱ) - 2 := by
    rw [show rest = ((groundSet ℱ).erase x).erase y from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyU⟩), card_erase_of_mem hxU]; omega
  have hinj : Set.InjOn (fun a : α ↦ maxAvoiding ℱ a) (rest : Set α) := fun a ha b hb hab ↦ by
    dsimp only at hab
    by_contra hne
    exact hmin.maxAvoiding_ne_of_ne (erase_subset _ _ (erase_subset _ _ ha))
      (erase_subset _ _ (erase_subset _ _ hb)) hne hab
  have hU_notMem : groundSet ℱ ∉ rest.image (fun a ↦ maxAvoiding ℱ a) := by
    simp only [mem_image, not_exists, not_and]
    exact fun a ha heq ↦ maxAvoiding_ne_groundSet (erase_subset _ _ (erase_subset _ _ ha)) heq
  have hn3 : 3 ≤ #(groundSet ℱ) := hmin.three_le_card_criticalSet.trans
    (card_le_card (criticalSet_subset_groundSet ℱ))
  have h𝒯_card : #𝒯 = #(groundSet ℱ) - 1 := by
    rw [show 𝒯 = insert (groundSet ℱ) _ from rfl, card_insert_of_notMem hU_notMem,
      card_image_of_injOn hinj, hrest_card]; omega
  have h𝒯_sub : 𝒯 ⊆ ℱ.filter (fun A ↦ x ∈ A ∧ y ∈ A) := fun A hA ↦ by
    rw [mem_filter]
    simp only [𝒯, mem_insert, mem_image] at hA
    rcases hA with rfl | ⟨a, ha, rfl⟩
    · exact ⟨hmin.isUnionClosed.biUnion_self_mem hmin.nonempty, hxU, hyU⟩
    · have ha1 := mem_erase.mp ha
      have ha2 := mem_erase.mp ha1.2
      exact ⟨hmin.maxAvoiding_mem a,
        hmin.mem_maxAvoiding_of_mem_criticalSet hx ha2.2 ha2.1,
        hmin.mem_maxAvoiding_of_mem_criticalSet hy ha2.2 ha1.1⟩
  rw [cellCount_true_true_eq_card_filter, ← h𝒯_card]
  exact card_le_card h𝒯_sub

/-- **Parity firewall (`N^+_{00} = N_{11} + 1`)**: in the empty-set-adjoined family `ℱ^+`,
the empty set enters the `00`-cell, shifting `N^+_{00}` by `+1` relative to `N_{11}`. -/
theorem IsMinimalCounterexample.cellCount_adjoinEmpty_false_false {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) :
    cellCount (adjoinEmpty ℱ) x y false false = cellCount ℱ x y true true + 1 := by
  have hfilt : (adjoinEmpty ℱ).filter (fun A ↦ x ∉ A ∧ y ∉ A) =
      insert ∅ (ℱ.filter (fun A ↦ x ∉ A ∧ y ∉ A)) := by
    ext A; simp only [mem_filter, mem_adjoinEmpty_iff, mem_insert]
    exact ⟨fun ⟨hA, hxA, hyA⟩ ↦ hA.imp id (fun h ↦ ⟨h, hxA, hyA⟩),
      fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ notMem_empty _, h ▸ notMem_empty _⟩)
        (fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inr h1, h2, h3⟩)⟩
  have hempty : ∅ ∉ ℱ.filter (fun A ↦ x ∉ A ∧ y ∉ A) := fun hmem ↦
    (isEmptyFree_iff_empty_notMem ℱ).mp hmin.isEmptyFree (mem_filter.mp hmem).1
  rw [cellCount_false_false_eq_card_filter, hfilt, card_insert_of_notMem hempty,
    ← cellCount_false_false_eq_card_filter, cellCount_false_false_eq_true_true ℱ hx hy]

end PairParity

/-! ### 9. Concrete non-vacuity sanity witness on `Fin 3` -/

section SanityWitness

/-- Concrete union-closed, empty-set-free, separating family on `Fin 3`:
`{{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}`, of height `2`. -/
@[expose] def exampleHeightTwoFamily : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}

lemma isUnionClosed_exampleHeightTwoFamily : exampleHeightTwoFamily.IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB; revert A B hA hB; decide

lemma isEmptyFree_exampleHeightTwoFamily : IsEmptyFree exampleHeightTwoFamily := by
  rw [isEmptyFree_iff_empty_notMem]; decide

lemma groundSet_exampleHeightTwoFamily : groundSet exampleHeightTwoFamily = univ := by
  decide

lemma isSeparating_exampleHeightTwoFamily : IsSeparating exampleHeightTwoFamily := by
  intro x hx y hy hxy; revert x y hx hy hxy; decide

lemma familyHeight_exampleHeightTwoFamily : familyHeight exampleHeightTwoFamily = 2 := by
  apply le_antisymm
  · rw [familyHeight_le_iff_not_exists_strictMono]
    rintro ⟨c, hc, hmem⟩
    have h01 : #(c 0) < #(c 1) := card_lt_card (hc (by decide : (0 : Fin 3) < 1))
    have h12 : #(c 1) < #(c 2) := card_lt_card (hc (by decide : (1 : Fin 3) < 2))
    have hcard_range : ∀ A ∈ exampleHeightTwoFamily, 2 ≤ #A ∧ #A ≤ 3 := by decide
    have h0 := (hcard_range (c 0) (hmem 0)).1
    have h2 := (hcard_range (c 2) (hmem 2)).2
    omega
  · rw [le_familyHeight_iff_exists_strictMono]
    let c : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {0, 1, 2}
    refine ⟨c, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · decide
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
    · intro i
      fin_cases i <;> dsimp [c] <;> decide

end SanityWitness

end Papers.arxiv_2608_25147
