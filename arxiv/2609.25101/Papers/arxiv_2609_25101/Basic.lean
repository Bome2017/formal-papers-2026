module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yimeng Wang, "The weighted union-set
   conjecture is false", arXiv:2609.25101, https://arxiv.org/abs/2609.25101. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonempty Union Closures, Coordinate Frequencies, and Coordinate Blow-Ups

This module develops the set-family preliminaries used throughout the formalization of Yimeng Wang,
*The weighted union-set conjecture is false* (`arXiv:2609.25101v1`), under standard Lean axioms:

1. **Binary union-closure and nonempty union closure**: `supClosed_coe_iff` and
   `nonemptyUnionClosure`, identifying `↑(nonemptyUnionClosure 𝒮)` with Mathlib's join-semilattice
   closure `supClosure (𝒮 : Set (Finset α))` (`coe_nonemptyUnionClosure`), together with inclusion,
   union-closure, minimality, fixed-point characterization, idempotence, nonemptiness, and
   empty-freeness preservation (`empty_mem_nonemptyUnionClosure_iff`).
2. **Coordinate incidence slices and normalized frequencies**: `coordSlice` and `coordFreq`, with
   membership, monotonicity, `[0, 1]` bounds, identification with `Finset.memberFreq`,
   zero-frequency characterization on nonempty families (`coordFreq_eq_zero_iff`), and incidence
   double-counting identities (`sum_card_coordSlice`, `sum_coordFreq`).
3. **Coordinate blow-ups (cloning maps)**: `IsCoordBlowup`, `blowupSet`, and `blowupFamily` for
   pairwise disjoint nonempty block systems `B : α → Finset β` partitioning `Y : Finset β`,
   establishing unique ancestor existence, membership transport, injectivity, preservation of
   cardinality, empty-freeness, and union-closure, and exact coordinate-frequency preservation on
   blocks (`IsCoordBlowup.coordFreq_blowupFamily_of_mem_block`) and vanishing off `Y`
   (`IsCoordBlowup.coordFreq_blowupFamily_eq_zero_of_notMem`).
4. **Parameterized union-closed abundance and bridges to `Finset.FranklUnionClosedConjecture`**:
   `HasUnionClosedAbundance` (`c`-abundance across union-closed families containing a nonempty set),
   `hasUnionClosedAbundance_iff_emptyFree` (via `k`-fold disjoint-ground-set Cartesian union powers
   deleting `∅`), and equivalences with the canonical `Finset.FranklUnionClosedConjecture`
   (`franklUnionClosedConjecture_iff_half`, `franklUnionClosedConjecture_iff_exists_ge_half`,
   `franklUnionClosedConjecture_iff_emptyFree`).

## Main declarations

* `Papers.arxiv_2609_25101.supClosed_coe_iff`,
  `Papers.arxiv_2609_25101.nonemptyUnionClosure`,
  `Papers.arxiv_2609_25101.coe_nonemptyUnionClosure`,
  `Papers.arxiv_2609_25101.subset_nonemptyUnionClosure`,
  `Papers.arxiv_2609_25101.supClosed_nonemptyUnionClosure`,
  `Papers.arxiv_2609_25101.nonemptyUnionClosure_min`,
  `Papers.arxiv_2609_25101.empty_mem_nonemptyUnionClosure_iff`.
* `Papers.arxiv_2609_25101.coordSlice`,
  `Papers.arxiv_2609_25101.card_coordSlice_eq_memberFreq`,
  `Papers.arxiv_2609_25101.coordFreq`,
  `Papers.arxiv_2609_25101.coordFreq_nonneg`,
  `Papers.arxiv_2609_25101.coordFreq_le_one`,
  `Papers.arxiv_2609_25101.coordFreq_eq_zero_iff`,
  `Papers.arxiv_2609_25101.sum_coordFreq`.
* `Papers.arxiv_2609_25101.blowupSet`,
  `Papers.arxiv_2609_25101.blowupFamily`,
  `Papers.arxiv_2609_25101.IsCoordBlowup`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.existsUnique_mem_block`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.card_blowupFamily`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.empty_mem_blowupFamily_iff`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.coordFreq_blowupFamily_of_mem_block`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.coordFreq_blowupFamily_eq_zero_of_notMem`.
* `Papers.arxiv_2609_25101.HasUnionClosedAbundance`,
  `Papers.arxiv_2609_25101.not_hasUnionClosedAbundance_of_gt_half`,
  `Papers.arxiv_2609_25101.hasUnionClosedAbundance_iff_emptyFree`,
  `Papers.arxiv_2609_25101.franklUnionClosedConjecture_iff_half`,
  `Papers.arxiv_2609_25101.franklUnionClosedConjecture_iff_exists_ge_half`,
  `Papers.arxiv_2609_25101.franklUnionClosedConjecture_iff_emptyFree`.

## Source correspondence

`main.tex` (`arXiv:2609.25101v1`):

* Section 1 (, , Notation):
  `Papers.arxiv_2609_25101.nonemptyUnionClosure`, `Papers.arxiv_2609_25101.coordSlice`,
  `Papers.arxiv_2609_25101.coordFreq`, `Papers.arxiv_2609_25101.HasUnionClosedAbundance`,
  `Papers.arxiv_2609_25101.hasUnionClosedAbundance_iff_emptyFree`,
  `Papers.arxiv_2609_25101.franklUnionClosedConjecture_iff_half`,
  `Papers.arxiv_2609_25101.franklUnionClosedConjecture_iff_exists_ge_half`,
  `Papers.arxiv_2609_25101.franklUnionClosedConjecture_iff_emptyFree`.
* Section 3: `Papers.arxiv_2609_25101.blowupSet`,
  `Papers.arxiv_2609_25101.blowupFamily`, `Papers.arxiv_2609_25101.IsCoordBlowup`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.card_blowupFamily`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.coordFreq_blowupFamily_of_mem_block`,
  `Papers.arxiv_2609_25101.IsCoordBlowup.coordFreq_blowupFamily_eq_zero_of_notMem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Finset
export PaperLib.Finset (memberFreq FranklUnionClosedConjecture)
end Finset

open Finset Function

namespace Papers.arxiv_2609_25101

/-! ### 1. Binary union-closure and nonempty union closure -/

section NonemptyUnionClosure

variable {α : Type*} [DecidableEq α]

/-- Characterization of `SupClosed` on a `Finset` family of finite sets via binary set union. -/
@[grind =]
theorem supClosed_coe_iff {ℱ : Finset (Finset α)} :
    SupClosed (ℱ : Set (Finset α)) ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ∪ B ∈ ℱ := by
  simp [SupClosed]

/-- The *nonempty union closure* `⟨𝒮⟩_∪` of a finite set family `𝒮 : Finset (Finset α)`,
consisting of all unions `𝒯.biUnion id` over nonempty subfamilies `𝒯 ⊆ 𝒮`. Unlike full union
closure (which always adjoins `∅` as the empty union), `nonemptyUnionClosure` coincides with the
join-semilattice closure `supClosure` and preserves empty-freeness. -/
def nonemptyUnionClosure (𝒮 : Finset (Finset α)) : Finset (Finset α) :=
  (𝒮.powerset.filter Finset.Nonempty).image (fun 𝒯 ↦ 𝒯.biUnion id)

/-- Definitional unfolding of `nonemptyUnionClosure`. -/
theorem nonemptyUnionClosure_def (𝒮 : Finset (Finset α)) :
    nonemptyUnionClosure 𝒮 =
      (𝒮.powerset.filter Finset.Nonempty).image (fun 𝒯 ↦ 𝒯.biUnion id) := rfl

/-- Membership in `nonemptyUnionClosure 𝒮` holds iff the set is the union of a nonempty subfamily
`𝒯 ⊆ 𝒮`. -/
@[grind =]
theorem mem_nonemptyUnionClosure_iff {𝒮 : Finset (Finset α)} {U : Finset α} :
    U ∈ nonemptyUnionClosure 𝒮 ↔ ∃ 𝒯 ⊆ 𝒮, 𝒯.Nonempty ∧ 𝒯.biUnion id = U := by
  simp only [nonemptyUnionClosure_def, mem_image, mem_filter, mem_powerset]
  exact ⟨fun ⟨𝒯, ⟨hsub, hne⟩, hU⟩ ↦ ⟨𝒯, hsub, hne, hU⟩,
    fun ⟨𝒯, hsub, hne, hU⟩ ↦ ⟨𝒯, ⟨hsub, hne⟩, hU⟩⟩

/-- Coercing `nonemptyUnionClosure 𝒮` to `Set (Finset α)` agrees with `supClosure ↑𝒮`. -/
@[simp]
theorem coe_nonemptyUnionClosure (𝒮 : Finset (Finset α)) :
    (nonemptyUnionClosure 𝒮 : Set (Finset α)) = supClosure (𝒮 : Set (Finset α)) := by
  ext U
  rw [mem_coe, mem_nonemptyUnionClosure_iff]
  change (∃ 𝒯 ⊆ 𝒮, 𝒯.Nonempty ∧ 𝒯.biUnion id = U) ↔
    ∃ (𝒯 : Finset (Finset α)) (h𝒯 : 𝒯.Nonempty), (𝒯 : Set (Finset α)) ⊆ 𝒮 ∧ 𝒯.sup' h𝒯 id = U
  refine ⟨fun ⟨𝒯, hsub, hne, hU⟩ ↦ ⟨𝒯, hne, coe_subset.mpr hsub, ?_⟩,
    fun ⟨𝒯, hne, hsub, hU⟩ ↦ ⟨𝒯, coe_subset.mp hsub, hne, ?_⟩⟩
  · rw [sup'_eq_sup, sup_eq_biUnion, hU]
  · rw [← sup_eq_biUnion, ← sup'_eq_sup hne, hU]

/-- Every member of `𝒮` lies in `nonemptyUnionClosure 𝒮`. -/
theorem subset_nonemptyUnionClosure (𝒮 : Finset (Finset α)) : 𝒮 ⊆ nonemptyUnionClosure 𝒮 := by
  rw [← coe_subset, coe_nonemptyUnionClosure]; exact subset_supClosure

/-- The nonempty union closure `nonemptyUnionClosure 𝒮` is union-closed. -/
theorem supClosed_nonemptyUnionClosure (𝒮 : Finset (Finset α)) :
    SupClosed (nonemptyUnionClosure 𝒮 : Set (Finset α)) := by
  rw [coe_nonemptyUnionClosure]; exact supClosed_supClosure

/-- `nonemptyUnionClosure 𝒮` is the smallest union-closed family containing `𝒮`. -/
theorem nonemptyUnionClosure_min {𝒮 ℱ : Finset (Finset α)} (hsub : 𝒮 ⊆ ℱ)
    (hℱ : SupClosed (ℱ : Set (Finset α))) : nonemptyUnionClosure 𝒮 ⊆ ℱ := by
  rw [← coe_subset, coe_nonemptyUnionClosure]; exact supClosure_min (coe_subset.mpr hsub) hℱ

/-- Fixed-point characterization: `nonemptyUnionClosure 𝒮 = 𝒮` iff `𝒮` is union-closed. -/
@[simp]
theorem nonemptyUnionClosure_eq_self {𝒮 : Finset (Finset α)} :
    nonemptyUnionClosure 𝒮 = 𝒮 ↔ SupClosed (𝒮 : Set (Finset α)) := by
  rw [← coe_inj, coe_nonemptyUnionClosure, supClosure_eq_self]

/-- Idempotence of `nonemptyUnionClosure`. -/
theorem nonemptyUnionClosure_idem (𝒮 : Finset (Finset α)) :
    nonemptyUnionClosure (nonemptyUnionClosure 𝒮) = nonemptyUnionClosure 𝒮 :=
  nonemptyUnionClosure_eq_self.mpr (supClosed_nonemptyUnionClosure 𝒮)

/-- `nonemptyUnionClosure 𝒮` is nonempty if and only if `𝒮` is nonempty. -/
@[simp]
theorem nonemptyUnionClosure_nonempty {𝒮 : Finset (Finset α)} :
    (nonemptyUnionClosure 𝒮).Nonempty ↔ 𝒮.Nonempty := by
  rw [← coe_nonempty, coe_nonemptyUnionClosure]
  refine ⟨fun ⟨U, 𝒯, h𝒯ne, h𝒯sub, _⟩ ↦ ?_, fun hne ↦ (coe_nonempty.mpr hne).mono subset_supClosure⟩
  obtain ⟨A, hA⟩ := h𝒯ne
  exact ⟨A, h𝒯sub hA⟩

/-- Empty-freeness preservation: `∅` belongs to `nonemptyUnionClosure 𝒮` iff `∅ ∈ 𝒮`. -/
@[simp]
theorem empty_mem_nonemptyUnionClosure_iff {𝒮 : Finset (Finset α)} :
    ∅ ∈ nonemptyUnionClosure 𝒮 ↔ ∅ ∈ 𝒮 := by
  refine ⟨fun h ↦ ?_, fun h ↦ subset_nonemptyUnionClosure 𝒮 h⟩
  obtain ⟨𝒯, h𝒯sub, ⟨A, hA⟩, hU⟩ := mem_nonemptyUnionClosure_iff.mp h
  have hA0 : A = ∅ := subset_empty.mp (hU ▸ subset_biUnion_of_mem id hA)
  exact hA0 ▸ h𝒯sub hA

end NonemptyUnionClosure

/-! ### 2. Coordinate incidence slices and normalized frequencies -/

section CoordSliceAndFreq

variable {α : Type*} [DecidableEq α]

/-- The *coordinate incidence slice* `ℋ_x = {A ∈ ℋ | x ∈ A}` of a set family `ℋ` at `x`. -/
def coordSlice (ℋ : Finset (Finset α)) (x : α) : Finset (Finset α) := ℋ.filter (x ∈ ·)

/-- Definitional unfolding of `coordSlice`. -/
theorem coordSlice_def (ℋ : Finset (Finset α)) (x : α) :
    coordSlice ℋ x = ℋ.filter (x ∈ ·) := rfl

/-- Membership in `coordSlice ℋ x`. -/
@[simp, grind =]
theorem mem_coordSlice {ℋ : Finset (Finset α)} {x : α} {A : Finset α} :
    A ∈ coordSlice ℋ x ↔ A ∈ ℋ ∧ x ∈ A := mem_filter

/-- Every coordinate slice of `ℋ` is a subfamily of `ℋ`. -/
theorem coordSlice_subset (ℋ : Finset (Finset α)) (x : α) : coordSlice ℋ x ⊆ ℋ :=
  filter_subset _ ℋ

/-- The cardinality of `coordSlice ℋ x` agrees with `Finset.memberFreq ℋ x`. -/
theorem card_coordSlice_eq_memberFreq (ℋ : Finset (Finset α)) (x : α) :
    #(coordSlice ℋ x) = ℋ.memberFreq x := by
  rw [coordSlice_def, PaperLib.Finset.memberFreq_def]

/-- The cardinality of any coordinate slice `coordSlice ℋ x` is at most `#ℋ`. -/
theorem card_coordSlice_le (ℋ : Finset (Finset α)) (x : α) : #(coordSlice ℋ x) ≤ #ℋ :=
  card_le_card (coordSlice_subset ℋ x)

/-- Monotonicity of `coordSlice` in the family argument. -/
theorem coordSlice_mono {ℋ₁ ℋ₂ : Finset (Finset α)} (h : ℋ₁ ⊆ ℋ₂) (x : α) :
    coordSlice ℋ₁ x ⊆ coordSlice ℋ₂ x := filter_subset_filter _ h

/-- Any coordinate slice of the empty family is empty. -/
@[simp]
theorem coordSlice_empty (x : α) : coordSlice (∅ : Finset (Finset α)) x = ∅ := filter_empty _

/-- Incidence double counting: summing slice cardinalities over a finite ground type `α` equals
the sum of member cardinalities over `ℋ`. -/
theorem sum_card_coordSlice [Fintype α] (ℋ : Finset (Finset α)) :
    ∑ x : α, #(coordSlice ℋ x) = ∑ A ∈ ℋ, #A := by
  simp only [coordSlice_def, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← card_filter, filter_mem_eq_inter, univ_inter]

/-- The *normalized coordinate frequency* `q_ℋ(x) = #ℋ_x / #ℋ` of `x` in `ℋ` (equal to `0` when
`ℋ = ∅`). -/
noncomputable def coordFreq (ℋ : Finset (Finset α)) (x : α) : ℝ :=
  (#(coordSlice ℋ x) : ℝ) / (#ℋ : ℝ)

/-- Definitional unfolding of `coordFreq`. -/
theorem coordFreq_def (ℋ : Finset (Finset α)) (x : α) :
    coordFreq ℋ x = (#(coordSlice ℋ x) : ℝ) / (#ℋ : ℝ) := rfl

/-- Coordinate frequencies are nonnegative. -/
theorem coordFreq_nonneg (ℋ : Finset (Finset α)) (x : α) : 0 ≤ coordFreq ℋ x := by
  rw [coordFreq_def]; positivity

/-- Coordinate frequencies are bounded above by `1`. -/
theorem coordFreq_le_one (ℋ : Finset (Finset α)) (x : α) : coordFreq ℋ x ≤ 1 := by
  rw [coordFreq_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_coordSlice_le ℋ x)) (Nat.cast_nonneg _)

/-- Every coordinate has frequency `0` in the empty family. -/
@[simp]
theorem coordFreq_empty (x : α) : coordFreq (∅ : Finset (Finset α)) x = 0 := by
  simp [coordFreq_def]

/-- For a nonempty family `ℋ`, `coordFreq ℋ x = 0` holds iff `x` belongs to no set in `ℋ`. -/
theorem coordFreq_eq_zero_iff {ℋ : Finset (Finset α)} (hℋ : ℋ.Nonempty) {x : α} :
    coordFreq ℋ x = 0 ↔ ∀ A ∈ ℋ, x ∉ A := by
  have hne : (#ℋ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hℋ).ne'
  rw [coordFreq_def, div_eq_zero_iff, or_iff_left hne, Nat.cast_eq_zero, card_eq_zero,
    coordSlice_def, filter_eq_empty_iff]

/-- Normalized incidence double counting: for a nonempty family `ℋ` on a finite ground type `α`,
the coordinate frequencies sum to the average set cardinality `(∑ A ∈ ℋ, (#A : ℝ)) / (#ℋ : ℝ)`. -/
theorem sum_coordFreq [Fintype α] {ℋ : Finset (Finset α)} (hℋ : ℋ.Nonempty) :
    ∑ x : α, coordFreq ℋ x = (∑ A ∈ ℋ, (#A : ℝ)) / (#ℋ : ℝ) := by
  have hne : (#ℋ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hℋ).ne'
  rw [eq_div_iff hne]
  calc
    (∑ x : α, coordFreq ℋ x) * (#ℋ : ℝ)
        = ∑ x : α, coordFreq ℋ x * (#ℋ : ℝ) := sum_mul _ _ _
    _ = ∑ x : α, (#(coordSlice ℋ x) : ℝ) :=
        Fintype.sum_congr _ _ fun x ↦ by rw [coordFreq_def, div_mul_cancel₀ _ hne]
    _ = ((∑ x : α, #(coordSlice ℋ x) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    _ = ∑ A ∈ ℋ, (#A : ℝ) := by rw [sum_card_coordSlice, Nat.cast_sum]

end CoordSliceAndFreq

/-! ### 3. Coordinate blow-ups (cloning maps) and frequency preservation -/

section CoordBlowup

section GeneralMap

variable {α β : Type*} [DecidableEq β]

/-- The *set blow-up* (or cloning) map `E_B(A) = ⋃_{v ∈ A} B v` associated to a block assignment
`B : α → Finset β`. -/
def blowupSet (B : α → Finset β) (A : Finset α) : Finset β := A.biUnion B

/-- Definitional unfolding of `blowupSet`. -/
theorem blowupSet_def (B : α → Finset β) (A : Finset α) : blowupSet B A = A.biUnion B := rfl

/-- The *family blow-up* `E_B(ℋ) = {E_B(A) | A ∈ ℋ}` of a finite set family `ℋ` along `B`. -/
def blowupFamily (B : α → Finset β) (ℋ : Finset (Finset α)) : Finset (Finset β) :=
  ℋ.image (blowupSet B)

/-- Definitional unfolding of `blowupFamily`. -/
theorem blowupFamily_def (B : α → Finset β) (ℋ : Finset (Finset α)) :
    blowupFamily B ℋ = ℋ.image (blowupSet B) := rfl

/-- Blowing up the empty set yields the empty set. -/
@[simp]
theorem blowupSet_empty (B : α → Finset β) : blowupSet B (∅ : Finset α) = ∅ := biUnion_empty

/-- Set blow-up commutes with binary union. -/
@[simp]
theorem blowupSet_union [DecidableEq α] (B : α → Finset β) (A₁ A₂ : Finset α) :
    blowupSet B (A₁ ∪ A₂) = blowupSet B A₁ ∪ blowupSet B A₂ := by
  ext y; simp [blowupSet_def, or_and_right, exists_or]

/-- Family blow-up is monotone with respect to inclusion. -/
theorem blowupFamily_mono {B : α → Finset β} {ℋ₁ ℋ₂ : Finset (Finset α)} (h : ℋ₁ ⊆ ℋ₂) :
    blowupFamily B ℋ₁ ⊆ blowupFamily B ℋ₂ := image_subset_image h

/-- Family blow-up preserves union-closure for any block assignment `B`. -/
theorem supClosed_blowupFamily [DecidableEq α] {B : α → Finset β} {ℋ : Finset (Finset α)}
    (hℋ : SupClosed (ℋ : Set (Finset α))) :
    SupClosed (blowupFamily B ℋ : Set (Finset β)) := by
  rw [supClosed_coe_iff] at hℋ ⊢
  intro X₁ hX₁ X₂ hX₂
  rw [blowupFamily_def] at hX₁ hX₂ ⊢
  obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hX₁
  obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hX₂
  rw [← blowupSet_union]
  exact mem_image_of_mem _ (hℋ hA₁ hA₂)

/-- `blowupFamily B ℋ` is nonempty if and only if `ℋ` is nonempty. -/
@[simp]
theorem blowupFamily_nonempty {B : α → Finset β} {ℋ : Finset (Finset α)} :
    (blowupFamily B ℋ).Nonempty ↔ ℋ.Nonempty := image_nonempty

end GeneralMap

section DisjointBlocks

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- `IsCoordBlowup B Y` states that `(B v)_{v : α}` is a family of nonempty, pairwise disjoint
finite blocks in `β` whose disjoint union over `α` equals `Y`. -/
def IsCoordBlowup (B : α → Finset β) (Y : Finset β) : Prop :=
  (∀ v, (B v).Nonempty) ∧ Pairwise (Disjoint on B) ∧ univ.biUnion B = Y

/-- Definitional unfolding of `IsCoordBlowup`. -/
theorem isCoordBlowup_def (B : α → Finset β) (Y : Finset β) :
    IsCoordBlowup B Y =
      ((∀ v, (B v).Nonempty) ∧ Pairwise (Disjoint on B) ∧ univ.biUnion B = Y) := rfl

/-- Logical characterization of `IsCoordBlowup`. -/
@[grind =]
theorem isCoordBlowup_iff {B : α → Finset β} {Y : Finset β} :
    IsCoordBlowup B Y ↔
      (∀ v, (B v).Nonempty) ∧ Pairwise (Disjoint on B) ∧ univ.biUnion B = Y := Iff.rfl

/-- Under `IsCoordBlowup B Y`, every blown-up set `blowupSet B A` is contained in `Y`. -/
theorem blowupSet_subset_of_isCoordBlowup {B : α → Finset β} {Y : Finset β}
    (hB : IsCoordBlowup B Y) (A : Finset α) : blowupSet B A ⊆ Y := by
  intro y hy
  rw [blowupSet_def, mem_biUnion] at hy
  obtain ⟨v, -, hyv⟩ := hy
  rw [← hB.2.2, mem_biUnion]
  exact ⟨v, mem_univ v, hyv⟩

/-- For `y ∈ B v` in a coordinate blow-up, `y ∈ blowupSet B A` holds iff `v ∈ A`. -/
theorem IsCoordBlowup.mem_blowupSet_iff {B : α → Finset β} {Y : Finset β}
    (hB : IsCoordBlowup B Y) {v : α} {y : β} (hy : y ∈ B v) {A : Finset α} :
    y ∈ blowupSet B A ↔ v ∈ A := by
  rw [blowupSet_def, mem_biUnion]
  refine ⟨fun ⟨u, huA, hyu⟩ ↦ ?_, fun hvA ↦ ⟨v, hvA, hy⟩⟩
  have huv : u = v := by
    by_contra hne
    exact disjoint_left.mp (hB.2.1 hne) hyu hy
  exact huv ▸ huA

/-- Every point `y ∈ Y` belongs to a unique block `B v` of a coordinate blow-up. -/
theorem IsCoordBlowup.existsUnique_mem_block {B : α → Finset β} {Y : Finset β}
    (hB : IsCoordBlowup B Y) {y : β} (hy : y ∈ Y) : ∃! v, y ∈ B v := by
  rw [← hB.2.2, mem_biUnion] at hy
  obtain ⟨v, -, hyv⟩ := hy
  refine ⟨v, hyv, fun u hyu ↦ ?_⟩
  by_contra hne
  exact disjoint_left.mp (hB.2.1 hne) hyu hyv

/-- The set blow-up map `blowupSet B` of a coordinate blow-up is injective. -/
theorem IsCoordBlowup.blowupSet_injective {B : α → Finset β} {Y : Finset β}
    (hB : IsCoordBlowup B Y) : Injective (blowupSet B) := by
  intro A₁ A₂ hEq
  ext v
  obtain ⟨y, hy⟩ := hB.1 v
  rw [← hB.mem_blowupSet_iff hy, hEq, hB.mem_blowupSet_iff hy]

/-- Coordinate blow-up preserves family cardinality. -/
theorem IsCoordBlowup.card_blowupFamily {B : α → Finset β} {Y : Finset β}
    (hB : IsCoordBlowup B Y) (ℋ : Finset (Finset α)) : #(blowupFamily B ℋ) = #ℋ :=
  card_image_of_injective ℋ hB.blowupSet_injective

/-- Coordinate blow-up preserves empty-freeness (`∅ ∈ blowupFamily B ℋ ↔ ∅ ∈ ℋ`). -/
theorem IsCoordBlowup.empty_mem_blowupFamily_iff {B : α → Finset β} {Y : Finset β}
    (hB : IsCoordBlowup B Y) {ℋ : Finset (Finset α)} : ∅ ∈ blowupFamily B ℋ ↔ ∅ ∈ ℋ := by
  rw [blowupFamily_def, mem_image]
  refine ⟨fun ⟨A, hA, hEq⟩ ↦ ?_, fun h0 ↦ ⟨∅, h0, blowupSet_empty B⟩⟩
  have hA0 : A = ∅ := hB.blowupSet_injective (hEq.trans (blowupSet_empty B).symm)
  exact hA0 ▸ hA

/-- For `y ∈ B v`, the coordinate slice of `blowupFamily B ℋ` at `y` is the blow-up of
`coordSlice ℋ v`. -/
theorem IsCoordBlowup.coordSlice_blowupFamily_of_mem_block [DecidableEq α]
    {B : α → Finset β} {Y : Finset β} (hB : IsCoordBlowup B Y) (ℋ : Finset (Finset α))
    {v : α} {y : β} (hy : y ∈ B v) :
    coordSlice (blowupFamily B ℋ) y = blowupFamily B (coordSlice ℋ v) := by
  ext X
  simp only [mem_coordSlice, blowupFamily_def, mem_image]
  refine ⟨fun ⟨⟨A, hA, hAX⟩, hyX⟩ ↦ ?_, fun ⟨A, ⟨hA, hvA⟩, hAX⟩ ↦ ?_⟩
  · subst hAX; exact ⟨A, ⟨hA, (hB.mem_blowupSet_iff hy).mp hyX⟩, rfl⟩
  · subst hAX; exact ⟨⟨A, hA, rfl⟩, (hB.mem_blowupSet_iff hy).mpr hvA⟩

/-- For `y ∈ B v`, the slice cardinality at `y` in `blowupFamily B ℋ` equals `#(coordSlice ℋ v)`. -/
theorem IsCoordBlowup.card_coordSlice_blowupFamily_of_mem_block [DecidableEq α]
    {B : α → Finset β} {Y : Finset β} (hB : IsCoordBlowup B Y) (ℋ : Finset (Finset α))
    {v : α} {y : β} (hy : y ∈ B v) :
    #(coordSlice (blowupFamily B ℋ) y) = #(coordSlice ℋ v) := by
  rw [hB.coordSlice_blowupFamily_of_mem_block ℋ hy, hB.card_blowupFamily]

/-- Exact coordinate-frequency preservation: for every `y ∈ B v`, the coordinate frequency of `y`
in `blowupFamily B ℋ` equals `coordFreq ℋ v`. -/
theorem IsCoordBlowup.coordFreq_blowupFamily_of_mem_block [DecidableEq α]
    {B : α → Finset β} {Y : Finset β} (hB : IsCoordBlowup B Y) (ℋ : Finset (Finset α))
    {v : α} {y : β} (hy : y ∈ B v) :
    coordFreq (blowupFamily B ℋ) y = coordFreq ℋ v := by
  rw [coordFreq_def, coordFreq_def, hB.card_coordSlice_blowupFamily_of_mem_block ℋ hy,
    hB.card_blowupFamily]

/-- Outside the target support `Y`, every coordinate slice of `blowupFamily B ℋ` is empty. -/
theorem IsCoordBlowup.coordSlice_blowupFamily_eq_empty_of_notMem
    {B : α → Finset β} {Y : Finset β} (hB : IsCoordBlowup B Y) (ℋ : Finset (Finset α))
    {z : β} (hz : z ∉ Y) : coordSlice (blowupFamily B ℋ) z = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro X hX
  rw [mem_coordSlice, blowupFamily_def, mem_image] at hX
  obtain ⟨⟨A, -, rfl⟩, hzX⟩ := hX
  exact hz (blowupSet_subset_of_isCoordBlowup hB A hzX)

/-- Outside the target support `Y`, the coordinate frequency in `blowupFamily B ℋ` vanishes. -/
theorem IsCoordBlowup.coordFreq_blowupFamily_eq_zero_of_notMem
    {B : α → Finset β} {Y : Finset β} (hB : IsCoordBlowup B Y) (ℋ : Finset (Finset α))
    {z : β} (hz : z ∉ Y) : coordFreq (blowupFamily B ℋ) z = 0 := by
  rw [coordFreq_def, hB.coordSlice_blowupFamily_eq_empty_of_notMem ℋ hz, card_empty]; simp

end DisjointBlocks

end CoordBlowup

/-! ### 4. Parameterized union-closed abundance and `Finset.FranklUnionClosedConjecture` -/

section EquivTransportHelpers

private def mapFamily {α β : Type*} [DecidableEq β] (e : α ≃ β) (ℱ : Finset (Finset α)) :
    Finset (Finset β) := ℱ.image (Finset.map e.toEmbedding)

private lemma card_mapFamily {α β : Type*} [DecidableEq β] (e : α ≃ β) (ℱ : Finset (Finset α)) :
    #(mapFamily e ℱ) = #ℱ := card_image_of_injective ℱ (map_injective e.toEmbedding)

private lemma supClosed_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {ℱ : Finset (Finset α)} (hℱ : SupClosed (ℱ : Set (Finset α))) :
    SupClosed (mapFamily e ℱ : Set (Finset β)) := by
  rw [supClosed_coe_iff] at hℱ ⊢
  intro X₁ hX₁ X₂ hX₂
  obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hX₁
  obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hX₂
  rw [← map_union]
  exact mem_image_of_mem _ (hℱ hA₁ hA₂)

private lemma exists_nonempty_mapFamily {α β : Type*} [DecidableEq β] (e : α ≃ β)
    {ℱ : Finset (Finset α)} (hne : ∃ S ∈ ℱ, S.Nonempty) :
    ∃ S' ∈ mapFamily e ℱ, S'.Nonempty := by
  obtain ⟨S, hS, hSne⟩ := hne
  exact ⟨S.map e.toEmbedding, mem_image_of_mem _ hS, map_nonempty.mpr hSne⟩

private lemma card_coordSlice_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) (x : α) :
    #(coordSlice (mapFamily e ℱ) (e x)) = #(coordSlice ℱ x) := by
  have heq : coordSlice (mapFamily e ℱ) (e x) = mapFamily e (coordSlice ℱ x) := by
    ext X
    simp only [mem_coordSlice, mapFamily, mem_image]
    refine ⟨fun ⟨⟨A, hA, hAX⟩, hex⟩ ↦ ?_, fun ⟨A, ⟨hA, hxA⟩, hAX⟩ ↦ ?_⟩
    · subst hAX; exact ⟨A, ⟨hA, (mem_map' e.toEmbedding).mp hex⟩, rfl⟩
    · subst hAX; exact ⟨⟨A, hA, rfl⟩, (mem_map' e.toEmbedding).mpr hxA⟩
  rw [heq, card_mapFamily]

end EquivTransportHelpers

section CartesianUnionPowerHelpers

private def tupleUnion {V : Type*} [DecidableEq V] {k : ℕ} (A : Fin k → Finset V) :
    Finset (Fin k × V) := univ.biUnion fun j : Fin k ↦ {j} ×ˢ A j

@[simp]
private lemma mem_tupleUnion {V : Type*} [DecidableEq V] {k : ℕ} {A : Fin k → Finset V}
    {p : Fin k × V} : p ∈ tupleUnion A ↔ p.2 ∈ A p.1 := by
  rcases p with ⟨j, v⟩; simp [tupleUnion]

private lemma tupleUnion_injective {V : Type*} [DecidableEq V] {k : ℕ} :
    Injective (tupleUnion (V := V) (k := k)) := by
  intro A B hEq; funext j; ext v
  simpa using congr_arg ((j, v) ∈ ·) hEq

private lemma tupleUnion_union {V : Type*} [DecidableEq V] {k : ℕ} (A B : Fin k → Finset V) :
    tupleUnion A ∪ tupleUnion B = tupleUnion (fun j ↦ A j ∪ B j) := by
  ext p; simp

private lemma tupleUnion_eq_empty_iff {V : Type*} [DecidableEq V] {k : ℕ}
    {A : Fin k → Finset V} : tupleUnion A = ∅ ↔ ∀ j, A j = ∅ := by
  simp [Finset.ext_iff, Prod.forall]

private def cartUnionPowerEraseEmpty {V : Type*} [DecidableEq V] (k : ℕ) (ℱ : Finset (Finset V)) :
    Finset (Finset (Fin k × V)) :=
  ((Fintype.piFinset fun _ : Fin k ↦ ℱ).image tupleUnion).erase ∅

private lemma empty_notMem_cartUnionPowerEraseEmpty {V : Type*} [DecidableEq V] (k : ℕ)
    (ℱ : Finset (Finset V)) : ∅ ∉ cartUnionPowerEraseEmpty k ℱ := notMem_erase ∅ _

private lemma card_cartUnionPowerEraseEmpty {V : Type*} [DecidableEq V] {k : ℕ}
    {ℱ : Finset (Finset V)} (h0 : ∅ ∈ ℱ) :
    #(cartUnionPowerEraseEmpty k ℱ) = #ℱ ^ k - 1 := by
  have hmem0 : (∅ : Finset (Fin k × V)) ∈
      (Fintype.piFinset fun _ : Fin k ↦ ℱ).image tupleUnion :=
    mem_image.mpr ⟨fun _ ↦ ∅, Fintype.mem_piFinset.mpr fun _ ↦ h0,
      tupleUnion_eq_empty_iff.mpr fun _ ↦ rfl⟩
  rw [cartUnionPowerEraseEmpty, card_erase_of_mem hmem0,
    card_image_of_injective _ tupleUnion_injective, Fintype.card_piFinset_const]

private lemma supClosed_cartUnionPowerEraseEmpty {V : Type*} [DecidableEq V] (k : ℕ)
    {ℱ : Finset (Finset V)} (hℱ : SupClosed (ℱ : Set (Finset V))) :
    SupClosed (cartUnionPowerEraseEmpty k ℱ : Set (Finset (Fin k × V))) := by
  rw [supClosed_coe_iff] at hℱ ⊢
  intro X₁ hX₁ X₂ hX₂
  rw [cartUnionPowerEraseEmpty, mem_erase, mem_image] at hX₁ hX₂ ⊢
  obtain ⟨hne₁, A₁, hA₁, rfl⟩ := hX₁
  obtain ⟨-, A₂, hA₂, rfl⟩ := hX₂
  refine ⟨fun hEq ↦ hne₁ (union_eq_empty.mp hEq).1, fun j ↦ A₁ j ∪ A₂ j,
    Fintype.mem_piFinset.mpr fun j ↦
      hℱ (Fintype.mem_piFinset.mp hA₁ j) (Fintype.mem_piFinset.mp hA₂ j),
    (tupleUnion_union A₁ A₂).symm⟩

private lemma card_coordSlice_cartUnionPowerEraseEmpty {V : Type*} [DecidableEq V] {k : ℕ}
    (ℱ : Finset (Finset V)) (p : Fin k × V) :
    #(coordSlice (cartUnionPowerEraseEmpty k ℱ) p) = #(coordSlice ℱ p.2) * #ℱ ^ (k - 1) := by
  rcases p with ⟨j, v⟩
  have hslice : coordSlice (cartUnionPowerEraseEmpty k ℱ) (j, v) =
      {A ∈ Fintype.piFinset fun _ : Fin k ↦ ℱ | A j ∈ coordSlice ℱ v}.image tupleUnion := by
    ext X
    simp only [mem_coordSlice, cartUnionPowerEraseEmpty, mem_erase, mem_image, mem_filter]
    refine ⟨fun ⟨⟨_, A, hA, hAX⟩, hjv⟩ ↦ ?_, fun ⟨A, ⟨hA, hvAj⟩, hAX⟩ ↦ ?_⟩
    · subst hAX
      rw [mem_tupleUnion] at hjv
      exact ⟨A, ⟨hA, Fintype.mem_piFinset.mp hA j, hjv⟩, rfl⟩
    · subst hAX
      have hjv : (j, v) ∈ tupleUnion A := mem_tupleUnion.mpr hvAj.2
      exact ⟨⟨ne_empty_of_mem hjv, A, hA, rfl⟩, hjv⟩
  rw [hslice, card_image_of_injective _ tupleUnion_injective,
    ← Fintype.piFinset_update_eq_filter_piFinset_mem _ j (coordSlice_subset ℱ v),
    Fintype.card_piFinset]
  change (∏ i ∈ univ, #(Function.update (fun _ : Fin k ↦ ℱ) j (coordSlice ℱ v) i)) = _
  rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  have herase : ∏ i ∈ univ.erase j,
      #(Function.update (fun _ : Fin k ↦ ℱ) j (coordSlice ℱ v) i) = #ℱ ^ (k - 1) := by
    calc
      ∏ i ∈ univ.erase j, #(Function.update (fun _ : Fin k ↦ ℱ) j (coordSlice ℱ v) i)
          = ∏ _i ∈ univ.erase j, #ℱ := prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (ne_of_mem_erase hi)]
      _ = #ℱ ^ (k - 1) := by rw [prod_const, card_erase_of_mem (mem_univ j), card_fin]
  rw [herase]

end CartesianUnionPowerHelpers

section FranklAbundance

/-- **Parameterized Union-Closed Abundance** at `c : ℝ`: for every finite ground type `V : Type`
and every union-closed family `ℱ : Finset (Finset V)` containing at least one nonempty set, some
element `i : V` belongs to at least `c * #ℱ` sets of `ℱ`. -/
def HasUnionClosedAbundance (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)),
    SupClosed (ℱ : Set (Finset V)) → (∃ S ∈ ℱ, S.Nonempty) →
      ∃ i : V, c * (#ℱ : ℝ) ≤ #(coordSlice ℱ i)

/-- Definitional unfolding of `HasUnionClosedAbundance`. -/
theorem hasUnionClosedAbundance_def (c : ℝ) :
    HasUnionClosedAbundance c =
      (∀ (V : Type) [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)),
        SupClosed (ℱ : Set (Finset V)) → (∃ S ∈ ℱ, S.Nonempty) →
          ∃ i : V, c * (#ℱ : ℝ) ≤ #(coordSlice ℱ i)) := rfl

/-- Characterization of `HasUnionClosedAbundance`. -/
theorem hasUnionClosedAbundance_iff {c : ℝ} :
    HasUnionClosedAbundance c ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)),
        SupClosed (ℱ : Set (Finset V)) → (∃ S ∈ ℱ, S.Nonempty) →
          ∃ i : V, c * (#ℱ : ℝ) ≤ #(coordSlice ℱ i) := Iff.rfl

/-- Downward monotonicity of `HasUnionClosedAbundance` in the abundance constant `c`. -/
theorem HasUnionClosedAbundance.mono {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : HasUnionClosedAbundance c₂) : HasUnionClosedAbundance c₁ := by
  intro V _ _ ℱ hℱ hne
  obtain ⟨i, hi⟩ := h V ℱ hℱ hne
  exact ⟨i, (mul_le_mul_of_nonneg_right hle (by positivity)).trans hi⟩

/-- Equivalence between `HasUnionClosedAbundance c` over all finite types `V : Type` and over
canonical finite ground sets `Fin n` (`n : ℕ`). -/
theorem hasUnionClosedAbundance_iff_fin {c : ℝ} :
    HasUnionClosedAbundance c ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        SupClosed (ℱ : Set (Finset (Fin n))) → (∃ S ∈ ℱ, S.Nonempty) →
          ∃ i : Fin n, c * (#ℱ : ℝ) ≤ #(coordSlice ℱ i) := by
  refine ⟨fun h n ℱ hℱ hne ↦ h (Fin n) ℱ hℱ hne, fun h V _ _ ℱ hℱ hne ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨i, hi⟩ := h (Fintype.card V) (mapFamily e ℱ)
    (supClosed_mapFamily e hℱ) (exists_nonempty_mapFamily e hne)
  have hslice := card_coordSlice_mapFamily e ℱ (e.symm i)
  rw [e.apply_symm_apply] at hslice
  exact ⟨e.symm i, by rwa [card_mapFamily, hslice] at hi⟩

/-- Universe-polymorphic transfer of `HasUnionClosedAbundance c` to any finite type `V : Type*`. -/
theorem HasUnionClosedAbundance.exists_coordSlice_ge {c : ℝ}
    (hc : HasUnionClosedAbundance c) {V : Type*} [Finite V] [DecidableEq V]
    {ℱ : Finset (Finset V)} (hℱ : SupClosed (ℱ : Set (Finset V)))
    (hne : ∃ S ∈ ℱ, S.Nonempty) :
    ∃ i : V, c * (#ℱ : ℝ) ≤ #(coordSlice ℱ i) := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨i, hi⟩ := hasUnionClosedAbundance_iff_fin.mp hc (Fintype.card V) (mapFamily e ℱ)
    (supClosed_mapFamily e hℱ) (exists_nonempty_mapFamily e hne)
  have hslice := card_coordSlice_mapFamily e ℱ (e.symm i)
  rw [e.apply_symm_apply] at hslice
  exact ⟨e.symm i, by rwa [card_mapFamily, hslice] at hi⟩

/-- Sharpness of `1 / 2`: `HasUnionClosedAbundance c` fails for every `c > 1 / 2` (witnessed by
`{∅, {0}}` on `Fin 2`). -/
theorem not_hasUnionClosedAbundance_of_gt_half {c : ℝ} (hc : 1 / 2 < c) :
    ¬ HasUnionClosedAbundance c := by
  intro hab
  let ℱ : Finset (Finset (Fin 2)) := {∅, {0}}
  have hℱ : SupClosed (ℱ : Set (Finset (Fin 2))) := by rw [supClosed_coe_iff]; decide
  have hne : ∃ S ∈ ℱ, S.Nonempty := ⟨{0}, by decide, singleton_nonempty 0⟩
  obtain ⟨i, hi⟩ := hab (Fin 2) ℱ hℱ hne
  have hcard : #ℱ = 2 := by decide
  have hs : #(coordSlice ℱ i) ≤ 1 := (by decide : ∀ j : Fin 2, #(coordSlice ℱ j) ≤ 1) i
  have hs_real : (#(coordSlice ℱ i) : ℝ) ≤ 1 := by exact_mod_cast hs
  rw [hcard] at hi
  push_cast at hi
  linarith

/-- Equivalence between the canonical `Finset.FranklUnionClosedConjecture` and
`HasUnionClosedAbundance (1 / 2)`. -/
theorem franklUnionClosedConjecture_iff_half :
    Finset.FranklUnionClosedConjecture ↔ HasUnionClosedAbundance (1 / 2) := by
  rw [PaperLib.Finset.franklUnionClosedConjecture_iff, hasUnionClosedAbundance_iff_fin]
  refine forall_congr' fun n ↦ forall_congr' fun ℱ ↦ ?_
  rw [PaperLib.Finset.isUnionClosed_def]
  refine imp_congr_right fun _ ↦ imp_congr_right fun hne ↦ ?_
  obtain ⟨S₀, hS₀, _⟩ := hne
  rw [PaperLib.Finset.hasAbundantElement_iff_exists ⟨S₀, hS₀⟩]
  refine exists_congr fun i ↦ ?_
  rw [← card_coordSlice_eq_memberFreq]
  constructor
  · intro h
    have h' : (#ℱ : ℝ) ≤ 2 * (#(coordSlice ℱ i) : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have h' : (#ℱ : ℝ) ≤ ((2 * #(coordSlice ℱ i) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'

/-- Equivalence between `Finset.FranklUnionClosedConjecture` and the existential constant
formulation `∃ c ≥ 1 / 2, HasUnionClosedAbundance c` of Conjecture 1.1. -/
theorem franklUnionClosedConjecture_iff_exists_ge_half :
    Finset.FranklUnionClosedConjecture ↔ ∃ c : ℝ, 1 / 2 ≤ c ∧ HasUnionClosedAbundance c := by
  rw [franklUnionClosedConjecture_iff_half]
  refine ⟨fun h ↦ ⟨1 / 2, le_rfl, h⟩, fun ⟨c, hc, hab⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact hab
  · exact absurd hab (not_hasUnionClosedAbundance_of_gt_half hlt)

/-- **Empty-Free Equivalence**: for every real `c`, `HasUnionClosedAbundance c` holds over all
union-closed families containing a nonempty set iff every nonempty, empty-free (`∅ ∉ ℱ`),
union-closed family admits a coordinate of frequency at least `c`. -/
theorem hasUnionClosedAbundance_iff_emptyFree {c : ℝ} :
    HasUnionClosedAbundance c ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)),
        ℱ.Nonempty → ∅ ∉ ℱ → SupClosed (ℱ : Set (Finset V)) →
          ∃ i : V, c ≤ coordFreq ℱ i := by
  refine ⟨fun hab V _ _ ℱ hℱne h0 hℱ ↦ ?_, fun hef V _ _ ℱ hℱ hne ↦ ?_⟩
  · obtain ⟨S, hS⟩ := hℱne
    have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun hEq ↦ h0 (hEq ▸ hS)
    obtain ⟨i, hi⟩ := hab V ℱ hℱ ⟨S, hS, hSne⟩
    have hpos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨S, hS⟩)
    exact ⟨i, by rw [coordFreq_def, le_div_iff₀ hpos]; exact hi⟩
  · obtain ⟨S₀, hS₀, hS₀ne⟩ := hne
    have hVne : Nonempty V := by obtain ⟨v₀, -⟩ := hS₀ne; exact ⟨v₀⟩
    by_cases h0 : ∅ ∈ ℱ
    · have hm_ge : 2 ≤ #ℱ :=
        one_lt_card.mpr ⟨S₀, hS₀, ∅, h0, nonempty_iff_ne_empty.mp hS₀ne⟩
      by_contra! hall
      let M : ℕ := univ.sup' univ_nonempty fun v : V ↦ #(coordSlice ℱ v)
      have hM_lt : (M : ℝ) < c * (#ℱ : ℝ) := by
        obtain ⟨v_max, -, hv_max⟩ := exists_mem_eq_sup' univ_nonempty
          (fun v : V ↦ #(coordSlice ℱ v))
        dsimp only [M]
        rw [hv_max]
        exact hall v_max
      have hδ_pos : 0 < c * (#ℱ : ℝ) - (M : ℝ) := sub_pos.mpr hM_lt
      set δ : ℝ := c * (#ℱ : ℝ) - (M : ℝ)
      obtain ⟨N, hN⟩ := exists_nat_gt (c / δ)
      let k : ℕ := N + 1
      let 𝒢 : Finset (Finset (Fin k × V)) := cartUnionPowerEraseEmpty k ℱ
      have h𝒢_card : #𝒢 = #ℱ ^ k - 1 := card_cartUnionPowerEraseEmpty h0
      have hpow_ge : 2 ≤ #ℱ ^ k :=
        (Nat.pow_le_pow_right (by omega) (Nat.succ_pos N) : 2 ^ 1 ≤ 2 ^ k).trans
          (Nat.pow_le_pow_left hm_ge k)
      have h𝒢_pos : 0 < #𝒢 := by omega
      obtain ⟨p, hp⟩ := hef (Fin k × V) 𝒢 (card_pos.mp h𝒢_pos)
        (empty_notMem_cartUnionPowerEraseEmpty k ℱ)
        (supClosed_cartUnionPowerEraseEmpty k hℱ)
      have h𝒢_pos_real : (0 : ℝ) < (#𝒢 : ℝ) := Nat.cast_pos.mpr h𝒢_pos
      rw [coordFreq_def, le_div_iff₀ h𝒢_pos_real,
        card_coordSlice_cartUnionPowerEraseEmpty, h𝒢_card] at hp
      have hcast_sub : ((#ℱ ^ k - 1 : ℕ) : ℝ) = (#ℱ : ℝ) ^ k - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ #ℱ ^ k), Nat.cast_pow, Nat.cast_one]
      rw [hcast_sub] at hp
      push_cast at hp
      have hv_le_M : (#(coordSlice ℱ p.2) : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.mpr (le_sup' (fun v : V ↦ #(coordSlice ℱ v)) (mem_univ p.2))
      have hp' : c * ((#ℱ : ℝ) ^ (N + 1) - 1) ≤ (M : ℝ) * (#ℱ : ℝ) ^ N := by
        simpa [k] using hp.trans (mul_le_mul_of_nonneg_right hv_le_M (by positivity))
      have hM_eq : (M : ℝ) = c * (#ℱ : ℝ) - δ := by ring
      have hlin : δ * (#ℱ : ℝ) ^ N ≤ c := by
        have hstep : c * ((#ℱ : ℝ) ^ (N + 1) - 1) ≤ (c * (#ℱ : ℝ) - δ) * (#ℱ : ℝ) ^ N := by
          rwa [← hM_eq]
        have hexp : (c * (#ℱ : ℝ) - δ) * (#ℱ : ℝ) ^ N =
            c * (#ℱ : ℝ) ^ (N + 1) - δ * (#ℱ : ℝ) ^ N := by rw [pow_succ']; ring
        linarith
      have hN_le_pow : (N : ℝ) ≤ (#ℱ : ℝ) ^ N := by
        exact_mod_cast (Nat.lt_two_pow_self (n := N)).le.trans (Nat.pow_le_pow_left hm_ge N)
      have hgt : c < δ * (#ℱ : ℝ) ^ N :=
        calc
          c = δ * (c / δ) := (mul_div_cancel₀ c hδ_pos.ne').symm
          _ < δ * (N : ℝ) := mul_lt_mul_of_pos_left hN hδ_pos
          _ ≤ δ * (#ℱ : ℝ) ^ N := mul_le_mul_of_nonneg_left hN_le_pow hδ_pos.le
      linarith
    · have hℱne : ℱ.Nonempty := ⟨S₀, hS₀⟩
      obtain ⟨i, hi⟩ := hef V ℱ hℱne h0 hℱ
      have hpos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hℱne)
      exact ⟨i, by rwa [coordFreq_def, le_div_iff₀ hpos] at hi⟩

/-- Empty-free characterization of `Finset.FranklUnionClosedConjecture`. -/
theorem franklUnionClosedConjecture_iff_emptyFree :
    Finset.FranklUnionClosedConjecture ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)),
        ℱ.Nonempty → ∅ ∉ ℱ → SupClosed (ℱ : Set (Finset V)) →
          ∃ i : V, 1 / 2 ≤ coordFreq ℱ i :=
  franklUnionClosedConjecture_iff_half.trans hasUnionClosedAbundance_iff_emptyFree

end FranklAbundance

end Papers.arxiv_2609_25101
