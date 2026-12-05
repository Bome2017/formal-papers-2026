module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth, "NOC NOC,
   who's there? Clustering systems of tree-child and normal networks", arXiv:2609.13336,
   https://arxiv.org/abs/2609.13336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth,
"NOC NOC, who's there? Clustering systems of tree-child and normal networks",
arXiv:2609.13336 (v1), https://arxiv.org/abs/2609.13336.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.13336/README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Cover

/-!
# Set Systems, Inclusion-Visibility, NOC Property, and Cover Relations (`arXiv:2609.13336`)

This module defines set systems, clustering systems, set overlap, inclusion-visibility, strict
compatibility, the not-overlap-covered (NOC) property, laminar families, hierarchies, poset
visibility, set covers, and inclusion cover relations, together with the fundamental equivalence
between inclusion-visibility, strict compatibility, and NOC from Anna Lindeberg and Marc Hellmuth,
*"NOC NOC, who's there? Clustering systems of tree-child and normal networks"*
(`arXiv:2609.13336v1`).

## Main declarations

* `Papers.«arxiv-2609.13336».IsSetSystem`, `Papers.«arxiv-2609.13336».IsClusteringSystem`,
  `Papers.«arxiv-2609.13336».Overlaps`, `Papers.«arxiv-2609.13336».overlapUnion`:
  set systems, clustering systems, set overlap, and unions of overlapping members.
* `Papers.«arxiv-2609.13336».IsInclusionVisibleWitness`,
  `Papers.«arxiv-2609.13336».IsInclusionVisible`,
  `Papers.«arxiv-2609.13336».IsStrictCompatible`,
  `Papers.«arxiv-2609.13336».isStrictCompatible_iff_forall_isInclusionVisible`:
  inclusion-visibility and its equivalence with strict compatibility.
* `Papers.«arxiv-2609.13336».IsNOCIn`, `Papers.«arxiv-2609.13336».IsNOCWitness`,
  `Papers.«arxiv-2609.13336».HasNOCProperty`:
  the not-overlap-covered (NOC) property and witnesses.
* `Papers.«arxiv-2609.13336».isInclusionVisibleWitness_iff_isNOCWitness`,
  `Papers.«arxiv-2609.13336».isInclusionVisible_iff_isNOCIn`,
  `Papers.«arxiv-2609.13336».forall_isInclusionVisible_iff_hasNOCProperty`,
  `Papers.«arxiv-2609.13336».isStrictCompatible_iff_hasNOCProperty`:
  equivalence between inclusion-visibility, strict compatibility, and NOC.
* `Papers.«arxiv-2609.13336».IsLaminar`, `Papers.«arxiv-2609.13336».IsHierarchy`,
  `Papers.«arxiv-2609.13336».IsPosetVisible`, `Papers.«arxiv-2609.13336».IsSetCover`,
  `Papers.«arxiv-2609.13336».IsInclusionMinimalSetCover`,
  `Papers.«arxiv-2609.13336».IsMinimumSetCover`, `Papers.«arxiv-2609.13336».maximalMembers`:
  order-theoretic and set-cover definitions from Section 5.
* `Papers.«arxiv-2609.13336».CoversIn`, `Papers.«arxiv-2609.13336».coverParents`,
  `Papers.«arxiv-2609.13336».IsClusterReticulation`,
  `Papers.«arxiv-2609.13336».coversIn_iff_covBy`:
  cover relations in finite set systems and their equivalence with `CovBy`.

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 1 (lines 128–129) & Section 2 (lines 197–200, 213–216): `IsSetSystem`,
  `IsClusteringSystem`, `Overlaps`, `overlapUnion`, `CoversIn`, `coverParents`,
  `IsClusterReticulation`.
* Section 3 (Definition 1, lines 244–259):
  `IsInclusionVisibleWitness`, `IsInclusionVisible`, `IsStrictCompatible`,
  `isStrictCompatible_iff_forall_isInclusionVisible`.
* Section 3 (Definition 2, lines 305–310): `IsNOCIn`, `IsNOCWitness`, `HasNOCProperty`.
* Section 3 (Lemma 4, lines 355–371):
  `isInclusionVisibleWitness_iff_isNOCWitness`, `isInclusionVisible_iff_isNOCIn`,
  `forall_isInclusionVisible_iff_hasNOCProperty`, `isStrictCompatible_iff_hasNOCProperty`.
* Section 5 (lines 588–630): `IsLaminar`, `IsHierarchy`, `IsPosetVisible`, `IsSetCover`,
  `IsInclusionMinimalSetCover`, `IsMinimumSetCover`, `maximalMembers`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function

/-! ### 1. Set systems, clustering systems, overlaps, and overlap unions -/

section SetSystems

variable {X : Type*}

/-- A set system on `X` is a nonempty finite family of finite subsets of `X`. -/
def IsSetSystem (ℭ : Finset (Finset X)) : Prop := ℭ.Nonempty

/-- Definitional unfolding of `IsSetSystem`. -/
lemma isSetSystem_def (ℭ : Finset (Finset X)) : IsSetSystem ℭ ↔ ℭ.Nonempty := Iff.rfl

/-- Characterization of `IsSetSystem`. -/
@[simp, grind =]
theorem isSetSystem_iff {ℭ : Finset (Finset X)} : IsSetSystem ℭ ↔ ℭ.Nonempty := Iff.rfl

/-- A clustering system on a finite ground type `X` contains `Finset.univ` and every singleton
`{x}`, and excludes `∅`. -/
def IsClusteringSystem [Fintype X] (ℭ : Finset (Finset X)) : Prop :=
  (Finset.univ : Finset X) ∈ ℭ ∧ ∅ ∉ ℭ ∧ ∀ x : X, ({x} : Finset X) ∈ ℭ

/-- Definitional unfolding of `IsClusteringSystem`. -/
lemma isClusteringSystem_def [Fintype X] (ℭ : Finset (Finset X)) :
    IsClusteringSystem ℭ ↔
      (Finset.univ : Finset X) ∈ ℭ ∧ ∅ ∉ ℭ ∧ ∀ x : X, ({x} : Finset X) ∈ ℭ := Iff.rfl

/-- Characterization of `IsClusteringSystem`. -/
@[grind =]
theorem isClusteringSystem_iff [Fintype X] {ℭ : Finset (Finset X)} :
    IsClusteringSystem ℭ ↔
      (Finset.univ : Finset X) ∈ ℭ ∧ ∅ ∉ ℭ ∧ ∀ x : X, ({x} : Finset X) ∈ ℭ := Iff.rfl

/-- The full ground set `Finset.univ` belongs to every clustering system. -/
theorem IsClusteringSystem.univ_mem [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (Finset.univ : Finset X) ∈ ℭ := hℭ.1

/-- The empty set does not belong to any clustering system. -/
theorem IsClusteringSystem.empty_notMem [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : ∅ ∉ ℭ := hℭ.2.1

/-- Every singleton belongs to a clustering system. -/
theorem IsClusteringSystem.singleton_mem [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (x : X) : ({x} : Finset X) ∈ ℭ := hℭ.2.2 x

/-- Every clustering system is a set system. -/
theorem IsClusteringSystem.isSetSystem [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : IsSetSystem ℭ := ⟨Finset.univ, hℭ.univ_mem⟩

/-- The ground type of a clustering system is nonempty. -/
theorem IsClusteringSystem.nonempty_ground [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu := hℭ.univ_mem
  rw [Finset.univ_eq_empty] at hu
  exact hℭ.empty_notMem hu

/-- Every member of a clustering system is nonempty. -/
theorem IsClusteringSystem.nonempty_of_mem [Fintype X] {ℭ : Finset (Finset X)} {C : Finset X}
    (hℭ : IsClusteringSystem ℭ) (hC : C ∈ ℭ) : C.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ hℭ.empty_notMem (h ▸ hC)

/-- Two finite sets `A` and `B` overlap if they share at least one element and neither is a subset
of the other. -/
def Overlaps (A B : Finset X) : Prop :=
  (∃ x ∈ A, x ∈ B) ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

/-- Definitional unfolding of `Overlaps`. -/
lemma overlaps_def (A B : Finset X) :
    Overlaps A B ↔ (∃ x ∈ A, x ∈ B) ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A := Iff.rfl

/-- Characterization of `Overlaps`. -/
@[grind =]
theorem overlaps_iff {A B : Finset X} :
    Overlaps A B ↔ (∃ x ∈ A, x ∈ B) ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A := Iff.rfl

/-- Overlap is symmetric. -/
theorem Overlaps.symm {A B : Finset X} (h : Overlaps A B) : Overlaps B A :=
  ⟨let ⟨x, hxA, hxB⟩ := h.1; ⟨x, hxB, hxA⟩, h.2.2, h.2.1⟩

/-- Symmetry equivalence for `Overlaps`. -/
theorem overlaps_comm {A B : Finset X} : Overlaps A B ↔ Overlaps B A :=
  ⟨Overlaps.symm, Overlaps.symm⟩

/-- No set overlaps itself. -/
@[simp]
theorem not_overlaps_self (A : Finset X) : ¬ Overlaps A A :=
  fun h ↦ h.2.1 Subset.rfl

/-- The empty set does not overlap any set on the left. -/
@[simp]
theorem not_overlaps_empty_left (B : Finset X) : ¬ Overlaps ∅ B :=
  fun h ↦ h.2.1 (empty_subset B)

/-- The empty set does not overlap any set on the right. -/
@[simp]
theorem not_overlaps_empty_right (A : Finset X) : ¬ Overlaps A ∅ :=
  fun h ↦ h.2.2 (empty_subset A)

/-- Two finite sets overlap if and only if their intersection is none of `∅`, `A`, or `B`. -/
theorem overlaps_iff_inter_notMem [DecidableEq X] {A B : Finset X} :
    Overlaps A B ↔ A ∩ B ∉ ({∅, A, B} : Finset (Finset X)) := by
  simp only [overlaps_iff, mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨⟨x, hxA, hxB⟩, hAB, hBA⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hx : x ∈ (∅ : Finset X) := h ▸ mem_inter.mpr ⟨hxA, hxB⟩
      exact notMem_empty x hx
    · intro h
      exact hAB (fun y hyA ↦ (mem_inter.mp (h ▸ hyA)).2)
    · intro h
      exact hBA (fun y hyB ↦ (mem_inter.mp (h ▸ hyB)).1)
  · rintro ⟨hne, hneA, hneB⟩
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    refine ⟨⟨x, hxA, hxB⟩, ?_, ?_⟩
    · intro hAB
      exact hneA (inter_eq_left.mpr hAB)
    · intro hBA
      exact hneB (inter_eq_right.mpr hBA)

/-- If two sets share an element `x`, they do not overlap if and only if one is a subset of the
other. -/
theorem not_overlaps_iff_of_mem {A B : Finset X} {x : X} (hxA : x ∈ A) (hxB : x ∈ B) :
    ¬ Overlaps A B ↔ A ⊆ B ∨ B ⊆ A := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    exact h ⟨⟨x, hxA, hxB⟩, hnot.1, hnot.2⟩
  · rintro (hAB | hBA) hOv
    · exact hOv.2.1 hAB
    · exact hOv.2.2 hBA

/-- Two distinct sets of equal cardinality that share an element must overlap. -/
theorem overlaps_of_mem_of_card_eq_of_ne {A B : Finset X} {x : X}
    (hxA : x ∈ A) (hxB : x ∈ B) (hcard : A.card = B.card) (hne : A ≠ B) : Overlaps A B := by
  refine ⟨⟨x, hxA, hxB⟩, ?_, ?_⟩
  · intro hAB
    exact hne (eq_of_subset_of_card_le hAB hcard.ge)
  · intro hBA
    exact hne.symm (eq_of_subset_of_card_le hBA hcard.le)

/-- The union of all members of `ℭ` that overlap `C`. -/
noncomputable def overlapUnion (ℭ : Finset (Finset X)) (C : Finset X) : Finset X := by
  classical exact (ℭ.filter (fun D ↦ Overlaps D C)).biUnion id

/-- Definitional unfolding of `overlapUnion`. -/
lemma overlapUnion_def (ℭ : Finset (Finset X)) (C : Finset X) :
    overlapUnion ℭ C = by classical exact (ℭ.filter (fun D ↦ Overlaps D C)).biUnion id := rfl

/-- Membership characterization for `overlapUnion`. -/
@[simp, grind =]
theorem mem_overlapUnion {ℭ : Finset (Finset X)} {C : Finset X} {x : X} :
    x ∈ overlapUnion ℭ C ↔ ∃ D ∈ ℭ, Overlaps D C ∧ x ∈ D := by
  classical
  simp [overlapUnion, and_assoc]

/-- `overlapUnion` is monotone with respect to inclusion of set systems. -/
theorem overlapUnion_mono {ℭ' ℭ : Finset (Finset X)} (h : ℭ' ⊆ ℭ) (C : Finset X) :
    overlapUnion ℭ' C ⊆ overlapUnion ℭ C := by
  intro x hx
  rw [mem_overlapUnion] at hx ⊢
  obtain ⟨D, hD, hOv, hxD⟩ := hx
  exact ⟨D, h hD, hOv, hxD⟩

end SetSystems

/-! ### 2. Inclusion-visibility, strict compatibility, and the NOC property -/

section InclusionVisibilityAndNOC

variable {X : Type*}

/-- An element `x` is an inclusion-visible witness for `C` in `ℭ` if `x ∈ C` and every member of
`ℭ` containing `x` is comparable with `C` under inclusion. -/
def IsInclusionVisibleWitness (ℭ : Finset (Finset X)) (C : Finset X) (x : X) : Prop :=
  x ∈ C ∧ ∀ D ∈ ℭ, x ∈ D → D ⊆ C ∨ C ⊆ D

/-- Definitional unfolding of `IsInclusionVisibleWitness`. -/
lemma isInclusionVisibleWitness_def (ℭ : Finset (Finset X)) (C : Finset X) (x : X) :
    IsInclusionVisibleWitness ℭ C x ↔ x ∈ C ∧ ∀ D ∈ ℭ, x ∈ D → D ⊆ C ∨ C ⊆ D := Iff.rfl

/-- Characterization of `IsInclusionVisibleWitness`. -/
@[simp, grind =]
theorem isInclusionVisibleWitness_iff {ℭ : Finset (Finset X)} {C : Finset X} {x : X} :
    IsInclusionVisibleWitness ℭ C x ↔ x ∈ C ∧ ∀ D ∈ ℭ, x ∈ D → D ⊆ C ∨ C ⊆ D := Iff.rfl

/-- A set `C` is inclusion-visible in `ℭ` if it admits an inclusion-visible witness in `ℭ`. -/
def IsInclusionVisible (ℭ : Finset (Finset X)) (C : Finset X) : Prop :=
  ∃ x : X, IsInclusionVisibleWitness ℭ C x

/-- Definitional unfolding of `IsInclusionVisible`. -/
lemma isInclusionVisible_def (ℭ : Finset (Finset X)) (C : Finset X) :
    IsInclusionVisible ℭ C ↔ ∃ x : X, IsInclusionVisibleWitness ℭ C x := Iff.rfl

/-- Characterization of `IsInclusionVisible`. -/
@[grind =]
theorem isInclusionVisible_iff {ℭ : Finset (Finset X)} {C : Finset X} :
    IsInclusionVisible ℭ C ↔ ∃ x : X, IsInclusionVisibleWitness ℭ C x := Iff.rfl

/-- The empty set is never inclusion-visible. -/
@[simp]
theorem not_isInclusionVisible_empty (ℭ : Finset (Finset X)) : ¬ IsInclusionVisible ℭ ∅ := by
  rintro ⟨x, hx, _⟩
  exact notMem_empty x hx

/-- A set system `ℭ` is strictly compatible if every `C ∈ ℭ` contains an element `x` such that
every `D ∈ ℭ` containing `x` is compatible with `C` (disjoint or inclusion-comparable). -/
def IsStrictCompatible (ℭ : Finset (Finset X)) : Prop :=
  ∀ C ∈ ℭ, ∃ x ∈ C, ∀ D ∈ ℭ, x ∈ D → Disjoint C D ∨ D ⊆ C ∨ C ⊆ D

/-- Definitional unfolding of `IsStrictCompatible`. -/
lemma isStrictCompatible_def (ℭ : Finset (Finset X)) :
    IsStrictCompatible ℭ ↔ ∀ C ∈ ℭ, ∃ x ∈ C, ∀ D ∈ ℭ, x ∈ D → Disjoint C D ∨ D ⊆ C ∨ C ⊆ D :=
  Iff.rfl

/-- Characterization of `IsStrictCompatible`. -/
@[grind =]
theorem isStrictCompatible_iff {ℭ : Finset (Finset X)} :
    IsStrictCompatible ℭ ↔ ∀ C ∈ ℭ, ∃ x ∈ C, ∀ D ∈ ℭ, x ∈ D → Disjoint C D ∨ D ⊆ C ∨ C ⊆ D :=
  Iff.rfl

/-- Strict compatibility is equivalent to every member of `ℭ` being inclusion-visible in `ℭ`. -/
theorem isStrictCompatible_iff_forall_isInclusionVisible {ℭ : Finset (Finset X)} :
    IsStrictCompatible ℭ ↔ ∀ C ∈ ℭ, IsInclusionVisible ℭ C := by
  constructor
  · intro h C hC
    obtain ⟨x, hxC, hx⟩ := h C hC
    refine ⟨x, hxC, fun D hD hxD ↦ ?_⟩
    rcases hx D hD hxD with hdisj | hsub
    · exact False.elim (not_disjoint_iff.mpr ⟨x, hxC, hxD⟩ hdisj)
    · exact hsub
  · intro h C hC
    obtain ⟨x, hxC, hx⟩ := h C hC
    exact ⟨x, hxC, fun D hD hxD ↦ Or.inr (hx D hD hxD)⟩

/-- A set `C` is not-overlap-covered (NOC) in `ℭ` if `C` is not contained in the union of all
members of `ℭ` overlapping `C`. -/
def IsNOCIn (ℭ : Finset (Finset X)) (C : Finset X) : Prop :=
  ¬ C ⊆ overlapUnion ℭ C

/-- Definitional unfolding of `IsNOCIn`. -/
lemma isNOCIn_def (ℭ : Finset (Finset X)) (C : Finset X) :
    IsNOCIn ℭ C ↔ ¬ C ⊆ overlapUnion ℭ C := Iff.rfl

/-- Characterization of `IsNOCIn`. -/
@[grind =]
theorem isNOCIn_iff {ℭ : Finset (Finset X)} {C : Finset X} :
    IsNOCIn ℭ C ↔ ¬ C ⊆ overlapUnion ℭ C := Iff.rfl

/-- The empty set is never NOC. -/
@[simp]
theorem not_isNOCIn_empty (ℭ : Finset (Finset X)) : ¬ IsNOCIn ℭ ∅ :=
  fun h ↦ h (empty_subset _)

/-- An element `x` is a NOC witness for `C` in `ℭ` if `x ∈ C` and `x` belongs to no member of `ℭ`
that overlaps `C`. -/
def IsNOCWitness (ℭ : Finset (Finset X)) (C : Finset X) (x : X) : Prop :=
  x ∈ C ∧ x ∉ overlapUnion ℭ C

/-- Definitional unfolding of `IsNOCWitness`. -/
lemma isNOCWitness_def (ℭ : Finset (Finset X)) (C : Finset X) (x : X) :
    IsNOCWitness ℭ C x ↔ x ∈ C ∧ x ∉ overlapUnion ℭ C := Iff.rfl

/-- Characterization of `IsNOCWitness` in terms of overlapping sets. -/
@[simp, grind =]
theorem isNOCWitness_iff {ℭ : Finset (Finset X)} {C : Finset X} {x : X} :
    IsNOCWitness ℭ C x ↔ x ∈ C ∧ ∀ D ∈ ℭ, Overlaps D C → x ∉ D := by
  simp [IsNOCWitness]

/-- Membership characterization of `IsNOCWitness` via set difference. -/
theorem isNOCWitness_iff_mem_sdiff [DecidableEq X] {ℭ : Finset (Finset X)} {C : Finset X}
    {x : X} : IsNOCWitness ℭ C x ↔ x ∈ C \ overlapUnion ℭ C := by
  simp [IsNOCWitness, mem_sdiff]

/-- A set `C` is NOC in `ℭ` if and only if it admits a NOC witness in `ℭ`. -/
theorem isNOCIn_iff_exists_isNOCWitness {ℭ : Finset (Finset X)} {C : Finset X} :
    IsNOCIn ℭ C ↔ ∃ x : X, IsNOCWitness ℭ C x := by
  rw [isNOCIn_iff, not_subset]
  simp [IsNOCWitness]

/-- A set system `ℭ` has the NOC property if every member `C ∈ ℭ` is NOC in `ℭ`. -/
def HasNOCProperty (ℭ : Finset (Finset X)) : Prop :=
  ∀ C ∈ ℭ, IsNOCIn ℭ C

/-- Definitional unfolding of `HasNOCProperty`. -/
lemma hasNOCProperty_def (ℭ : Finset (Finset X)) :
    HasNOCProperty ℭ ↔ ∀ C ∈ ℭ, IsNOCIn ℭ C := Iff.rfl

/-- Characterization of `HasNOCProperty`. -/
@[grind =]
theorem hasNOCProperty_iff {ℭ : Finset (Finset X)} :
    HasNOCProperty ℭ ↔ ∀ C ∈ ℭ, IsNOCIn ℭ C := Iff.rfl

/-- A set system with the NOC property cannot contain the empty set. -/
theorem HasNOCProperty.empty_notMem {ℭ : Finset (Finset X)} (h : HasNOCProperty ℭ) : ∅ ∉ ℭ :=
  fun h0 ↦ not_isNOCIn_empty ℭ (h ∅ h0)

/-- Every member of a set system with the NOC property is nonempty. -/
theorem HasNOCProperty.nonempty_of_mem {ℭ : Finset (Finset X)} {C : Finset X}
    (h : HasNOCProperty ℭ) (hC : C ∈ ℭ) : C.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ h.empty_notMem (h0 ▸ hC)

/-- An element is an inclusion-visible witness for `C` in `ℭ` if and only if it is a NOC witness
for `C` in `ℭ`. -/
theorem isInclusionVisibleWitness_iff_isNOCWitness {ℭ : Finset (Finset X)} {C : Finset X}
    {x : X} : IsInclusionVisibleWitness ℭ C x ↔ IsNOCWitness ℭ C x := by
  rw [isInclusionVisibleWitness_iff, isNOCWitness_iff]
  constructor
  · rintro ⟨hxC, h⟩
    refine ⟨hxC, fun D hD hOv hxD ↦ ?_⟩
    rcases h D hD hxD with hDC | hCD
    · exact hOv.2.1 hDC
    · exact hOv.2.2 hCD
  · rintro ⟨hxC, h⟩
    refine ⟨hxC, fun D hD hxD ↦ ?_⟩
    exact (not_overlaps_iff_of_mem hxD hxC).mp fun hOv ↦ h D hD hOv hxD

/-- A set `C` is inclusion-visible in `ℭ` if and only if it is NOC in `ℭ`. -/
theorem isInclusionVisible_iff_isNOCIn {ℭ : Finset (Finset X)} {C : Finset X} :
    IsInclusionVisible ℭ C ↔ IsNOCIn ℭ C := by
  rw [isInclusionVisible_iff, isNOCIn_iff_exists_isNOCWitness]
  simp_rw [isInclusionVisibleWitness_iff_isNOCWitness]

/-- Every member of `ℭ` is inclusion-visible in `ℭ` if and only if `ℭ` has the NOC property. -/
theorem forall_isInclusionVisible_iff_hasNOCProperty {ℭ : Finset (Finset X)} :
    (∀ C ∈ ℭ, IsInclusionVisible ℭ C) ↔ HasNOCProperty ℭ := by
  simp_rw [isInclusionVisible_iff_isNOCIn, hasNOCProperty_iff]

/-- A set system is strictly compatible if and only if it has the NOC property. -/
theorem isStrictCompatible_iff_hasNOCProperty {ℭ : Finset (Finset X)} :
    IsStrictCompatible ℭ ↔ HasNOCProperty ℭ :=
  isStrictCompatible_iff_forall_isInclusionVisible.trans
    forall_isInclusionVisible_iff_hasNOCProperty

end InclusionVisibilityAndNOC

/-! ### 3. Laminar systems, hierarchies, poset visibility, set covers, and covers -/

section CombinatorialDefs

variable {X : Type*}

/-- A set system is laminar if no two of its members overlap. -/
def IsLaminar (ℭ : Finset (Finset X)) : Prop :=
  ∀ C ∈ ℭ, ∀ D ∈ ℭ, ¬ Overlaps C D

/-- Definitional unfolding of `IsLaminar`. -/
lemma isLaminar_def (ℭ : Finset (Finset X)) :
    IsLaminar ℭ ↔ ∀ C ∈ ℭ, ∀ D ∈ ℭ, ¬ Overlaps C D := Iff.rfl

/-- Characterization of `IsLaminar`. -/
@[grind =]
theorem isLaminar_iff {ℭ : Finset (Finset X)} :
    IsLaminar ℭ ↔ ∀ C ∈ ℭ, ∀ D ∈ ℭ, ¬ Overlaps C D := Iff.rfl

/-- A hierarchy on a finite ground type `X` is a laminar clustering system. -/
def IsHierarchy [Fintype X] (ℭ : Finset (Finset X)) : Prop :=
  IsClusteringSystem ℭ ∧ IsLaminar ℭ

/-- Definitional unfolding of `IsHierarchy`. -/
lemma isHierarchy_def [Fintype X] (ℭ : Finset (Finset X)) :
    IsHierarchy ℭ ↔ IsClusteringSystem ℭ ∧ IsLaminar ℭ := Iff.rfl

/-- Characterization of `IsHierarchy`. -/
@[grind =]
theorem isHierarchy_iff [Fintype X] {ℭ : Finset (Finset X)} :
    IsHierarchy ℭ ↔ IsClusteringSystem ℭ ∧ IsLaminar ℭ := Iff.rfl

/-- Every hierarchy is a clustering system. -/
theorem IsHierarchy.isClusteringSystem [Fintype X] {ℭ : Finset (Finset X)}
    (h : IsHierarchy ℭ) : IsClusteringSystem ℭ := h.1

/-- Every hierarchy is laminar. -/
theorem IsHierarchy.isLaminar [Fintype X] {ℭ : Finset (Finset X)}
    (h : IsHierarchy ℭ) : IsLaminar ℭ := h.2

/-- A clustering system is a hierarchy if and only if every pair of members satisfies
`C ∩ D ∈ {∅, C, D}`. -/
theorem isHierarchy_iff_inter_mem [Fintype X] [DecidableEq X] {ℭ : Finset (Finset X)} :
    IsHierarchy ℭ ↔
      IsClusteringSystem ℭ ∧
        ∀ C ∈ ℭ, ∀ D ∈ ℭ, C ∩ D ∈ ({∅, C, D} : Finset (Finset X)) := by
  simp only [isHierarchy_iff, isLaminar_iff, overlaps_iff_inter_notMem, not_not]

/-- An element `y` in a preorder `P` is poset-visible if there exists a minimal element `x ≤ y`
such that `y` is comparable with every element in the up-set `{z | x ≤ z}`. -/
def IsPosetVisible {P : Type*} [Preorder P] (y : P) : Prop :=
  ∃ x ≤ y, Minimal (fun _ : P ↦ True) x ∧ ∀ z : P, x ≤ z → z ≤ y ∨ y ≤ z

/-- Definitional unfolding of `IsPosetVisible`. -/
lemma isPosetVisible_def {P : Type*} [Preorder P] (y : P) :
    IsPosetVisible y ↔
      ∃ x ≤ y, Minimal (fun _ : P ↦ True) x ∧ ∀ z : P, x ≤ z → z ≤ y ∨ y ≤ z := Iff.rfl

/-- Characterization of `IsPosetVisible`. -/
@[grind =]
theorem isPosetVisible_iff {P : Type*} [Preorder P] {y : P} :
    IsPosetVisible y ↔
      ∃ x ≤ y, Minimal (fun _ : P ↦ True) x ∧ ∀ z : P, x ≤ z → z ≤ y ∨ y ≤ z := Iff.rfl

/-- A subfamily `𝔗 ⊆ ℭ` is a set cover of `X` if every element `x : X` belongs to some `T ∈ 𝔗`. -/
def IsSetCover (ℭ 𝔗 : Finset (Finset X)) : Prop :=
  𝔗 ⊆ ℭ ∧ ∀ x : X, ∃ T ∈ 𝔗, x ∈ T

/-- Definitional unfolding of `IsSetCover`. -/
lemma isSetCover_def (ℭ 𝔗 : Finset (Finset X)) :
    IsSetCover ℭ 𝔗 ↔ 𝔗 ⊆ ℭ ∧ ∀ x : X, ∃ T ∈ 𝔗, x ∈ T := Iff.rfl

/-- Characterization of `IsSetCover`. -/
@[grind =]
theorem isSetCover_iff {ℭ 𝔗 : Finset (Finset X)} :
    IsSetCover ℭ 𝔗 ↔ 𝔗 ⊆ ℭ ∧ ∀ x : X, ∃ T ∈ 𝔗, x ∈ T := Iff.rfl

/-- On a finite ground type `X`, `IsSetCover ℭ 𝔗` is equivalent to `𝔗 ⊆ ℭ` and
`𝔗.biUnion id = Finset.univ`. -/
theorem isSetCover_iff_biUnion_eq_univ [Fintype X] [DecidableEq X]
    {ℭ 𝔗 : Finset (Finset X)} :
    IsSetCover ℭ 𝔗 ↔ 𝔗 ⊆ ℭ ∧ 𝔗.biUnion id = Finset.univ := by
  simp only [isSetCover_iff, Finset.ext_iff, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]

/-- A set cover `𝔗` in `ℭ` is inclusion-minimal if no proper subfamily of `𝔗` is a set cover of
`X`. -/
def IsInclusionMinimalSetCover (ℭ 𝔗 : Finset (Finset X)) : Prop :=
  IsSetCover ℭ 𝔗 ∧ ∀ 𝔗' ⊆ 𝔗, IsSetCover ℭ 𝔗' → 𝔗' = 𝔗

/-- Definitional unfolding of `IsInclusionMinimalSetCover`. -/
lemma isInclusionMinimalSetCover_def (ℭ 𝔗 : Finset (Finset X)) :
    IsInclusionMinimalSetCover ℭ 𝔗 ↔
      IsSetCover ℭ 𝔗 ∧ ∀ 𝔗' ⊆ 𝔗, IsSetCover ℭ 𝔗' → 𝔗' = 𝔗 := Iff.rfl

/-- Characterization of `IsInclusionMinimalSetCover`. -/
@[grind =]
theorem isInclusionMinimalSetCover_iff {ℭ 𝔗 : Finset (Finset X)} :
    IsInclusionMinimalSetCover ℭ 𝔗 ↔
      IsSetCover ℭ 𝔗 ∧ ∀ 𝔗' ⊆ 𝔗, IsSetCover ℭ 𝔗' → 𝔗' = 𝔗 := Iff.rfl

/-- A set cover `𝔗` in `ℭ` is a minimum set cover if it has minimum cardinality among all set
covers of `X` in `ℭ`. -/
def IsMinimumSetCover (ℭ 𝔗 : Finset (Finset X)) : Prop :=
  IsSetCover ℭ 𝔗 ∧ ∀ 𝔗', IsSetCover ℭ 𝔗' → 𝔗.card ≤ 𝔗'.card

/-- Definitional unfolding of `IsMinimumSetCover`. -/
lemma isMinimumSetCover_def (ℭ 𝔗 : Finset (Finset X)) :
    IsMinimumSetCover ℭ 𝔗 ↔ IsSetCover ℭ 𝔗 ∧ ∀ 𝔗', IsSetCover ℭ 𝔗' → 𝔗.card ≤ 𝔗'.card := Iff.rfl

/-- Characterization of `IsMinimumSetCover`. -/
@[grind =]
theorem isMinimumSetCover_iff {ℭ 𝔗 : Finset (Finset X)} :
    IsMinimumSetCover ℭ 𝔗 ↔ IsSetCover ℭ 𝔗 ∧ ∀ 𝔗', IsSetCover ℭ 𝔗' → 𝔗.card ≤ 𝔗'.card := Iff.rfl

/-- The inclusion-maximal members of a finite set family `ℭ`. -/
noncomputable def maximalMembers (ℭ : Finset (Finset X)) : Finset (Finset X) := by
  classical exact ℭ.filter (fun T ↦ ∀ S ∈ ℭ, T ⊆ S → S = T)

/-- Definitional unfolding of `maximalMembers`. -/
lemma maximalMembers_def (ℭ : Finset (Finset X)) :
    maximalMembers ℭ = by classical exact ℭ.filter (fun T ↦ ∀ S ∈ ℭ, T ⊆ S → S = T) := rfl

/-- Membership characterization for `maximalMembers`. -/
@[simp, grind =]
theorem mem_maximalMembers {ℭ : Finset (Finset X)} {T : Finset X} :
    T ∈ maximalMembers ℭ ↔ T ∈ ℭ ∧ ∀ S ∈ ℭ, T ⊆ S → S = T := by
  classical
  simp [maximalMembers]

/-- `A` covers `B` in `ℭ` (`CoversIn ℭ A B`) if `B ⊂ A` and no member `C ∈ ℭ` lies strictly
between `B` and `A`. -/
def CoversIn (ℭ : Finset (Finset X)) (A B : Finset X) : Prop :=
  B ⊂ A ∧ ¬ ∃ C ∈ ℭ, B ⊂ C ∧ C ⊂ A

/-- Definitional unfolding of `CoversIn`. -/
lemma coversIn_def (ℭ : Finset (Finset X)) (A B : Finset X) :
    CoversIn ℭ A B ↔ B ⊂ A ∧ ¬ ∃ C ∈ ℭ, B ⊂ C ∧ C ⊂ A := Iff.rfl

/-- Characterization of `CoversIn`. -/
@[grind =]
theorem coversIn_iff {ℭ : Finset (Finset X)} {A B : Finset X} :
    CoversIn ℭ A B ↔ B ⊂ A ∧ ¬ ∃ C ∈ ℭ, B ⊂ C ∧ C ⊂ A := Iff.rfl

/-- On the inclusion poset `{C : Finset X // C ∈ ℭ}`, `CoversIn ℭ A.1 B.1` coincides with Mathlib's
order-theoretic cover relation `B ⋖ A`. -/
theorem coversIn_iff_covBy {ℭ : Finset (Finset X)} {A B : {C : Finset X // C ∈ ℭ}} :
    CoversIn ℭ A.1 B.1 ↔ B ⋖ A := by
  rw [coversIn_iff]
  constructor
  · rintro ⟨hBA, hno⟩
    exact ⟨hBA, fun C hBC hCA ↦ hno ⟨C.1, C.2, hBC, hCA⟩⟩
  · rintro ⟨hBA, hcov⟩
    exact ⟨hBA, fun ⟨C, hC, hBC, hCA⟩ ↦ hcov (c := ⟨C, hC⟩) hBC hCA⟩

/-- The finset of members of `ℭ` that cover `B` in `ℭ`. -/
noncomputable def coverParents (ℭ : Finset (Finset X)) (B : Finset X) : Finset (Finset X) := by
  classical exact ℭ.filter (fun A ↦ CoversIn ℭ A B)

/-- Definitional unfolding of `coverParents`. -/
lemma coverParents_def (ℭ : Finset (Finset X)) (B : Finset X) :
    coverParents ℭ B = by classical exact ℭ.filter (fun A ↦ CoversIn ℭ A B) := rfl

/-- Membership characterization for `coverParents`. -/
@[simp, grind =]
theorem mem_coverParents {ℭ : Finset (Finset X)} {A B : Finset X} :
    A ∈ coverParents ℭ B ↔ A ∈ ℭ ∧ CoversIn ℭ A B := by
  classical simp [coverParents]

/-- A set `B` is a cluster reticulation in `ℭ` if it has strictly more than one cover parent in
`ℭ`. -/
def IsClusterReticulation (ℭ : Finset (Finset X)) (B : Finset X) : Prop :=
  1 < (coverParents ℭ B).card

/-- Definitional unfolding of `IsClusterReticulation`. -/
lemma isClusterReticulation_def (ℭ : Finset (Finset X)) (B : Finset X) :
    IsClusterReticulation ℭ B ↔ 1 < (coverParents ℭ B).card := Iff.rfl

/-- Characterization of `IsClusterReticulation`. -/
@[grind =]
theorem isClusterReticulation_iff {ℭ : Finset (Finset X)} {B : Finset X} :
    IsClusterReticulation ℭ B ↔ 1 < (coverParents ℭ B).card := Iff.rfl

/-- In a clustering system on `X`, `Finset.univ` has no cover parents. -/
theorem coverParents_univ_eq_empty [Fintype X] (ℭ : Finset (Finset X)) :
    coverParents ℭ (Finset.univ : Finset X) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro A hA
  have hsub := (mem_coverParents.mp hA).2.1
  exact hsub.2 (Finset.subset_univ A)

/-- In a clustering system on `X`, `Finset.univ` is not a cluster reticulation. -/
theorem not_isClusterReticulation_univ [Fintype X] (ℭ : Finset (Finset X)) :
    ¬ IsClusterReticulation ℭ (Finset.univ : Finset X) := by
  rw [isClusterReticulation_iff, coverParents_univ_eq_empty, Finset.card_empty]
  decide

end CombinatorialDefs

end Papers.arxiv_2609_13336
