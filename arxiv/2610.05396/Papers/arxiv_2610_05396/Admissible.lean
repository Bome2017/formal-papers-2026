/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.Powerset

/-!
# Admissible Subsets for Symplectic Renner Monoids

Formalization of Section 2 (lines 139–218) of Reginald Koo and Zhenheng Li,
*Enumeration of Upper Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

On `Fin m` (indexing `{1, …, m}` via zero-based `0, …, m - 1`), the order-reversing involution
`i ↦ m + 1 - i` is represented canonically by Mathlib's `Fin.rev` (`Fin.revPerm`). A subset
`I : Finset (Fin m)` is *admissible* (`IsAdmissible I`) if `I = Finset.univ` or
`Disjoint (I.image Fin.rev) I`, and *proper admissible* (`IsProperAdmissible I`) if it is
admissible and `I ≠ Finset.univ`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Admissible and proper admissible predicates**:
  `IsAdmissible`, `isAdmissible_def`, `isAdmissible_iff`, `instDecidablePredIsAdmissible`,
  `isAdmissible_univ`, `isAdmissible_empty`, `isAdmissible_iff_forall`, `image_rev_image_rev`,
  `image_rev_univ`, `IsAdmissible.rev_image`, `IsProperAdmissible`, `isProperAdmissible_def`,
  `isProperAdmissible_iff`, `instDecidablePredIsProperAdmissible`,
  `IsProperAdmissible.isAdmissible`, `IsProperAdmissible.ne_univ`,
  `isProperAdmissible_iff_disjoint`, `IsProperAdmissible.disjoint_rev`,
  `IsProperAdmissible.rev_notMem`, `isProperAdmissible_empty`, `IsProperAdmissible.rev_image`,
  `IsProperAdmissible.insert`.
- **Families of admissible subsets**:
  `admissibleSubsets`, `admissibleSubsets_def`, `mem_admissibleSubsets`,
  `properAdmissibleSubsets`, `properAdmissibleSubsets_def`, `mem_properAdmissibleSubsets`,
  `properAdmissibleSubsets_eq_erase`, `admissibleSubsets_one_eq`, `card_admissibleSubsets_one`,
  `admissibleSubsets_two_eq`, `card_admissibleSubsets_two`.
- **Closure properties and parity/cardinality bounds**:
  `IsAdmissible.inter`, `IsProperAdmissible.subset`,
  `IsProperAdmissible.isAdmissible_subset`, `rev_ne_self_of_even`,
  `isAdmissible_singleton_of_even`, `isAdmissible_pair_of_even`,
  `exists_isAdmissible_pair_rev_even_two`, `not_isProperAdmissible_pair_rev`,
  `not_isAdmissible_pair_rev_of_four_le`, `two_mul_card_le_of_isProperAdmissible`,
  `card_le_half_of_isProperAdmissible`, `card_le_of_mem_properAdmissibleSubsets`.
- **Interior shift `τ` and boundary insertion**:
  `interiorEmbed`, `interiorEmbed_apply`, `val_interiorEmbed`, `interiorEmbed_rev`,
  `interiorEmbed_ne_zero`, `interiorEmbed_ne_rev_zero`, `tauLift`, `tauLift_def`,
  `mem_tauLift`, `mem_tauLift_apply`, `card_tauLift`, `tauLift_image_rev`,
  `zero_notMem_tauLift`, `rev_zero_notMem_tauLift`, `tauMap`, `tauMap_def`, `mem_tauMap`,
  `tauMap_tauLift`, `tauLift_tauMap_of_subset`, `tauMap_image_rev`,
  `interiorAdmissibleSubsets`, `interiorAdmissibleSubsets_def`, `mem_interiorAdmissibleSubsets`,
  `mem_interiorAdmissibleSubsets_iff`, `mem_interiorAdmissibleSubsets_of_one_le`, `tau_lemma_a`,
  `tauLift_mem_interiorAdmissibleSubsets_iff`, `tau_lemma_b`, `tau_lemma_insert_interior`.

## Source correspondence

Corresponds to Section 2 (lines 139–218) of
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`:
- Definition `\label{admissibleDefinition}` (lines 159–165):
  `IsAdmissible`, `IsProperAdmissible`, `admissibleSubsets`, `properAdmissibleSubsets`, and
  their `_def`/`_iff`/membership APIs.
- Explicit examples for `n = 1, 2` (lines 166–174):
  `admissibleSubsets_one_eq`, `card_admissibleSubsets_one`,
  `admissibleSubsets_two_eq`, `card_admissibleSubsets_two`.
- Lemma `\label{lemma:intersection}` (lines 176–178):
  `IsAdmissible.inter`, `IsProperAdmissible.subset`,
  `IsProperAdmissible.isAdmissible_subset`.
- Lemma `\label{basicFacts}` (lines 181–193):
  - part a): `rev_ne_self_of_even`, `isAdmissible_singleton_of_even`;
  - part b): `isAdmissible_pair_of_even`;
  - part c): `exists_isAdmissible_pair_rev_even_two`,
    `not_isProperAdmissible_pair_rev`, `not_isAdmissible_pair_rev_of_four_le`;
  - part d): `two_mul_card_le_of_isProperAdmissible`, `card_le_half_of_isProperAdmissible`,
    `card_le_of_mem_properAdmissibleSubsets`.
- Lemma `\label{tau-lemma}` (lines 199–217):
  `interiorEmbed`, `tauLift`, `tauMap`, `interiorAdmissibleSubsets`, `tau_lemma_a`,
  `tauLift_mem_interiorAdmissibleSubsets_iff`, `tau_lemma_b`, `tau_lemma_insert_interior`.

## Formalization Notes

Statement discrepancy in `\label{basicFacts}` part c (line 189 of
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`):
when `m = 2` (so `m` is even, corresponding to `n = 1`), `{i, Fin.rev i}` equals `Finset.univ` on
`Fin 2` and is therefore admissible by Definition `\label{admissibleDefinition}`
(`exists_isAdmissible_pair_rev_even_two`), matching the paper's own listing of `\mathscr{A}_1` at
line 168. Two sharp repairs hold: `{i, Fin.rev i}` is never proper admissible for any even `m`
(`not_isProperAdmissible_pair_rev`), and is never admissible for even `m ≥ 4`
(`not_isAdmissible_pair_rev_of_four_le`).
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

section FinsetHelpers

open Finset

/-- When `m` is even, the order-reversing involution `Fin.rev` has no fixed points on `Fin m`. -/
theorem rev_ne_self_of_even {m : ℕ} (hm : Even m) (i : Fin m) : Fin.rev i ≠ i := by
  rcases hm with ⟨k, rfl⟩
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_rev] at hv
  omega

/-! ### Admissible and proper admissible subsets -/

/-- A subset `I : Finset (Fin m)` is *admissible* if `I = Finset.univ` or `I` is disjoint from
its image under `Fin.rev`. -/
def IsAdmissible {m : ℕ} (I : Finset (Fin m)) : Prop :=
  I = univ ∨ Disjoint (I.image Fin.rev) I

/-- Definitional equality for `IsAdmissible`. -/
theorem isAdmissible_def {m : ℕ} (I : Finset (Fin m)) :
    IsAdmissible I = (I = univ ∨ Disjoint (I.image Fin.rev) I) :=
  rfl

/-- Logical characterization of `IsAdmissible`. -/
theorem isAdmissible_iff {m : ℕ} {I : Finset (Fin m)} :
    IsAdmissible I ↔ I = univ ∨ Disjoint (I.image Fin.rev) I :=
  Iff.rfl

/-- Decidability of `IsAdmissible`. -/
instance instDecidablePredIsAdmissible {m : ℕ} : DecidablePred (@IsAdmissible m) :=
  fun I ↦ decidable_of_iff (I = univ ∨ Disjoint (I.image Fin.rev) I) isAdmissible_iff.symm

/-- `Finset.univ` is admissible in `Fin m`. -/
@[simp, grind ←]
theorem isAdmissible_univ {m : ℕ} : IsAdmissible (univ : Finset (Fin m)) :=
  Or.inl rfl

/-- The empty finset is admissible in `Fin m`. -/
@[simp, grind ←]
theorem isAdmissible_empty {m : ℕ} : IsAdmissible (∅ : Finset (Fin m)) :=
  Or.inr (by simp)

/-- Elementwise characterization of admissibility: `I` is admissible iff `I = univ` or `Fin.rev i`
never lies in `I` for `i ∈ I`. -/
theorem isAdmissible_iff_forall {m : ℕ} {I : Finset (Fin m)} :
    IsAdmissible I ↔ I = univ ∨ ∀ i ∈ I, Fin.rev i ∉ I := by
  rw [isAdmissible_iff]
  refine or_congr_right ?_
  rw [disjoint_left]
  constructor
  · intro h i hi hrev
    exact h (mem_image_of_mem Fin.rev hi) hrev
  · intro h a ha
    rcases mem_image.mp ha with ⟨i, hi, rfl⟩
    exact h i hi

/-- Mapping a finset twice by `Fin.rev` recovers the original finset. -/
@[scoped simp]
theorem image_rev_image_rev {m : ℕ} (I : Finset (Fin m)) :
    (I.image Fin.rev).image Fin.rev = I := by
  rw [image_image]
  ext x
  simp

/-- The image of `Finset.univ` under `Fin.rev` is `Finset.univ`. -/
theorem image_rev_univ {m : ℕ} : (univ : Finset (Fin m)).image Fin.rev = univ := by
  ext x
  simp only [mem_image, mem_univ, true_and, iff_true]
  exact ⟨Fin.rev x, Fin.rev_rev x⟩

/-- If `I` is admissible, then `I.image Fin.rev` is also admissible. -/
theorem IsAdmissible.rev_image {m : ℕ} {I : Finset (Fin m)} (hI : IsAdmissible I) :
    IsAdmissible (I.image Fin.rev) := by
  rcases hI with rfl | hdisj
  · rw [image_rev_univ]
    exact isAdmissible_univ
  · exact Or.inr (by rw [image_rev_image_rev]; exact hdisj.symm)

/-- A subset `I : Finset (Fin m)` is *proper admissible* if it is admissible and `I ≠ univ`. -/
def IsProperAdmissible {m : ℕ} (I : Finset (Fin m)) : Prop :=
  IsAdmissible I ∧ I ≠ univ

/-- Definitional equality for `IsProperAdmissible`. -/
theorem isProperAdmissible_def {m : ℕ} (I : Finset (Fin m)) :
    IsProperAdmissible I = (IsAdmissible I ∧ I ≠ univ) :=
  rfl

/-- Logical characterization of `IsProperAdmissible`. -/
theorem isProperAdmissible_iff {m : ℕ} {I : Finset (Fin m)} :
    IsProperAdmissible I ↔ IsAdmissible I ∧ I ≠ univ :=
  Iff.rfl

/-- Decidability of `IsProperAdmissible`. -/
instance instDecidablePredIsProperAdmissible {m : ℕ} : DecidablePred (@IsProperAdmissible m) :=
  fun I ↦ decidable_of_iff (IsAdmissible I ∧ I ≠ univ) isProperAdmissible_iff.symm

/-- Every proper admissible finset is admissible. -/
theorem IsProperAdmissible.isAdmissible {m : ℕ} {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) : IsAdmissible I :=
  hI.1

/-- Every proper admissible finset is distinct from `Finset.univ`. -/
theorem IsProperAdmissible.ne_univ {m : ℕ} {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) : I ≠ univ :=
  hI.2

/-- A proper admissible finset is disjoint from its image under `Fin.rev`. -/
theorem IsProperAdmissible.disjoint_rev {m : ℕ} {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) : Disjoint (I.image Fin.rev) I :=
  hI.1.resolve_left hI.2

/-- If `I` is proper admissible and `i ∈ I`, then `Fin.rev i ∉ I`. -/
theorem IsProperAdmissible.rev_notMem {m : ℕ} {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) {i : Fin m} (hi : i ∈ I) : Fin.rev i ∉ I :=
  disjoint_left.mp hI.disjoint_rev (mem_image_of_mem Fin.rev hi)

/-- For `1 ≤ m`, `I : Finset (Fin m)` is proper admissible if and only if `I.image Fin.rev` and
`I` are disjoint. -/
theorem isProperAdmissible_iff_disjoint {m : ℕ} (hm : 1 ≤ m) {I : Finset (Fin m)} :
    IsProperAdmissible I ↔ Disjoint (I.image Fin.rev) I := by
  refine ⟨IsProperAdmissible.disjoint_rev, fun hdisj ↦ ⟨Or.inr hdisj, fun huniv ↦ ?_⟩⟩
  let z : Fin m := ⟨0, hm⟩
  have hz : z ∈ I := huniv ▸ mem_univ z
  have hrevz : Fin.rev z ∈ I := huniv ▸ mem_univ (Fin.rev z)
  exact disjoint_left.mp hdisj (mem_image_of_mem Fin.rev hz) hrevz

/-- For `1 ≤ m`, the empty finset in `Fin m` is proper admissible. -/
theorem isProperAdmissible_empty {m : ℕ} (hm : 1 ≤ m) :
    IsProperAdmissible (∅ : Finset (Fin m)) :=
  (isProperAdmissible_iff_disjoint hm).mpr (by simp)

/-- If `I` is proper admissible, then `I.image Fin.rev` is also proper admissible. -/
theorem IsProperAdmissible.rev_image {m : ℕ} {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) : IsProperAdmissible (I.image Fin.rev) := by
  refine ⟨hI.isAdmissible.rev_image, fun huniv ↦ hI.ne_univ ?_⟩
  have h := congrArg (image Fin.rev) huniv
  simpa [image_rev_univ] using h

/-- Inserting `x` into a proper admissible finset in even dimension preserves proper admissibility
provided `Fin.rev x ∉ I`. -/
theorem IsProperAdmissible.insert {m : ℕ} (hm : Even m) {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) {x : Fin m} (hxrev : Fin.rev x ∉ I) :
    IsProperAdmissible (insert x I) := by
  have hm1 : 1 ≤ m := x.pos
  rw [isProperAdmissible_iff_disjoint hm1, image_insert, disjoint_insert_left,
    disjoint_insert_right]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_insert, not_or]
    exact ⟨rev_ne_self_of_even hm x, hxrev⟩
  · intro hximg
    rcases mem_image.mp hximg with ⟨y, hyI, hyx⟩
    have hy : y = Fin.rev x := Fin.rev_eq_iff.mp hyx
    exact hxrev (hy ▸ hyI)
  · exact hI.disjoint_rev

/-! ### Closure properties and parity/cardinality bounds -/

/-- The intersection of two admissible subsets is admissible. -/
theorem IsAdmissible.inter {m : ℕ} {I J : Finset (Fin m)}
    (hI : IsAdmissible I) (hJ : IsAdmissible J) : IsAdmissible (I ∩ J) := by
  rcases hI with rfl | hI
  · simpa using hJ
  · rcases hJ with rfl | hJ
    · rw [inter_univ]
      exact Or.inr hI
    · exact Or.inr (hI.mono (image_subset_image inter_subset_left) inter_subset_left)

/-- Every subset of a proper admissible set is proper admissible. -/
theorem IsProperAdmissible.subset {m : ℕ} {I J : Finset (Fin m)}
    (hJ : IsProperAdmissible J) (hIJ : I ⊆ J) : IsProperAdmissible I := by
  refine ⟨Or.inr (hJ.disjoint_rev.mono (image_subset_image hIJ) hIJ), fun huniv ↦ hJ.ne_univ ?_⟩
  exact univ_subset_iff.mp (huniv ▸ hIJ)

/-- Every subset of a proper admissible set is admissible. -/
theorem IsProperAdmissible.isAdmissible_subset {m : ℕ} {I J : Finset (Fin m)}
    (hJ : IsProperAdmissible J) (hIJ : I ⊆ J) : IsAdmissible I :=
  (hJ.subset hIJ).isAdmissible

/-- When `m` is even, every singleton `{i}` in `Fin m` is admissible. -/
theorem isAdmissible_singleton_of_even {m : ℕ} (hm : Even m) (i : Fin m) :
    IsAdmissible ({i} : Finset (Fin m)) :=
  Or.inr (by simp [rev_ne_self_of_even hm i])

/-- When `m` is even and `j ≠ Fin.rev i`, the subset `{i, j}` in `Fin m` is admissible. -/
theorem isAdmissible_pair_of_even {m : ℕ} (hm : Even m) {i j : Fin m}
    (hj : j ≠ Fin.rev i) : IsAdmissible ({i, j} : Finset (Fin m)) := by
  refine Or.inr ?_
  rw [image_insert, image_singleton, disjoint_insert_left, disjoint_singleton_left]
  refine ⟨?_, ?_⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨rev_ne_self_of_even hm i, hj.symm⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨Fin.rev_ne_iff.mpr hj, rev_ne_self_of_even hm j⟩

/-- For even `m`, `{i, Fin.rev i}` is never proper admissible. -/
theorem not_isProperAdmissible_pair_rev {m : ℕ} (hm : Even m) (i : Fin m) :
    ¬ IsProperAdmissible ({i, Fin.rev i} : Finset (Fin m)) := by
  rcases hm with ⟨k, rfl⟩
  intro hI
  exact disjoint_left.mp hI.disjoint_rev
    (mem_image_of_mem Fin.rev (mem_insert_self i _))
    (mem_insert.mpr (Or.inr (mem_singleton_self _)))

/-- For even `m ≥ 4`, `{i, Fin.rev i}` is never admissible. -/
theorem not_isAdmissible_pair_rev_of_four_le {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (i : Fin m) :
    ¬ IsAdmissible ({i, Fin.rev i} : Finset (Fin m)) := by
  intro hI
  rcases hI with huniv | hdisj
  · have hcard : ({i, Fin.rev i} : Finset (Fin m)).card = 2 :=
      card_pair (rev_ne_self_of_even hm i).symm
    have huniv_card : ({i, Fin.rev i} : Finset (Fin m)).card = m := by
      rw [huniv, card_univ, Fintype.card_fin]
    omega
  · exact disjoint_left.mp hdisj
      (mem_image_of_mem Fin.rev (mem_insert_self i _))
      (mem_insert.mpr (Or.inr (mem_singleton_self _)))

/-- For even `m`, any proper admissible subset `I : Finset (Fin m)` satisfies `2 * I.card ≤ m`. -/
theorem two_mul_card_le_of_isProperAdmissible {m : ℕ} (hm : Even m) {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) : 2 * I.card ≤ m := by
  rcases hm with ⟨k, rfl⟩
  have hunion : (I.image Fin.rev ∪ I).card = (I.image Fin.rev).card + I.card :=
    card_union_of_disjoint hI.disjoint_rev
  have hrev : (I.image Fin.rev).card = I.card :=
    card_image_of_injective I Fin.rev_injective
  have hle : (I.image Fin.rev ∪ I).card ≤ (univ : Finset (Fin (k + k))).card :=
    card_le_univ _
  rw [card_univ, Fintype.card_fin] at hle
  omega

/-- For even `m`, any proper admissible subset `I : Finset (Fin m)` satisfies `I.card ≤ m / 2`. -/
theorem card_le_half_of_isProperAdmissible {m : ℕ} (hm : Even m) {I : Finset (Fin m)}
    (hI : IsProperAdmissible I) : I.card ≤ m / 2 := by
  have h := two_mul_card_le_of_isProperAdmissible hm hI
  omega

end FinsetHelpers

/-! ### Families of admissible subsets and small examples -/

/-- The finset `\mathscr{A}_n` of all admissible subsets of `Fin (2 * n)`. -/
def admissibleSubsets (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  Finset.univ.filter IsAdmissible

/-- Filtering representation of `admissibleSubsets`. -/
theorem admissibleSubsets_def (n : ℕ) :
    admissibleSubsets n = Finset.univ.filter IsAdmissible :=
  rfl

/-- Membership in `admissibleSubsets n` is equivalent to `IsAdmissible`. -/
@[simp, grind =]
theorem mem_admissibleSubsets {n : ℕ} {I : Finset (Fin (2 * n))} :
    I ∈ admissibleSubsets n ↔ IsAdmissible I := by
  simp [admissibleSubsets_def]

/-- The finset `\mathscr{A}_n^\times` of all proper admissible subsets of `Fin (2 * n)`. -/
def properAdmissibleSubsets (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  Finset.univ.filter IsProperAdmissible

/-- Filtering representation of `properAdmissibleSubsets`. -/
theorem properAdmissibleSubsets_def (n : ℕ) :
    properAdmissibleSubsets n = Finset.univ.filter IsProperAdmissible :=
  rfl

/-- Membership in `properAdmissibleSubsets n` is equivalent to `IsProperAdmissible`. -/
@[simp, grind =]
theorem mem_properAdmissibleSubsets {n : ℕ} {I : Finset (Fin (2 * n))} :
    I ∈ properAdmissibleSubsets n ↔ IsProperAdmissible I := by
  simp [properAdmissibleSubsets_def]

/-- `properAdmissibleSubsets n` is `admissibleSubsets n` with `Finset.univ` erased. -/
theorem properAdmissibleSubsets_eq_erase (n : ℕ) :
    properAdmissibleSubsets n = (admissibleSubsets n).erase Finset.univ := by
  ext I
  simp [isProperAdmissible_iff, and_comm]

/-- Explicit enumeration of `\mathscr{A}_1`. -/
theorem admissibleSubsets_one_eq :
    admissibleSubsets 1 = {∅, {0}, {1}, Finset.univ} := by
  decide

/-- Cardinality of `\mathscr{A}_1`. -/
theorem card_admissibleSubsets_one : (admissibleSubsets 1).card = 4 := by
  decide

/-- Explicit enumeration of `\mathscr{A}_2`. -/
theorem admissibleSubsets_two_eq :
    admissibleSubsets 2 =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, Finset.univ} := by
  decide

/-- Cardinality of `\mathscr{A}_2`. -/
theorem card_admissibleSubsets_two : (admissibleSubsets 2).card = 10 := by
  decide

/-- At `m = 2` (even), `{i, Fin.rev i}` is admissible, witnessing why `m ≥ 4` (or proper
admissibility) is required in `\label{basicFacts}` part c). -/
theorem exists_isAdmissible_pair_rev_even_two :
    Even 2 ∧ ∃ i : Fin 2, IsAdmissible ({i, Fin.rev i} : Finset (Fin 2)) :=
  ⟨even_two, 0, by decide⟩

/-- Every proper admissible subset of `Fin (2 * n)` has cardinality at most `n`. -/
theorem card_le_of_mem_properAdmissibleSubsets {n : ℕ} {I : Finset (Fin (2 * n))}
    (hI : I ∈ properAdmissibleSubsets n) : I.card ≤ n := by
  have h := card_le_half_of_isProperAdmissible (even_two_mul n)
    (mem_properAdmissibleSubsets.mp hI)
  omega

/-! ### The interior shift `τ` and boundary insertion lemmas -/

/-- Canonical embedding of `Fin (2 * (n - 1))` into the interior `{1, …, 2n - 2}` of
`Fin (2 * n)`, inverse to `τ(k) = k - 1`. -/
def interiorEmbed {n : ℕ} (hn : 1 ≤ n) : Fin (2 * (n - 1)) ↪ Fin (2 * n) where
  toFun i := ⟨i.1 + 1, by omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

/-- Evaluation of `interiorEmbed`. -/
@[simp, grind =]
theorem interiorEmbed_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n - 1))) :
    interiorEmbed hn i = ⟨i.1 + 1, by omega⟩ :=
  rfl

/-- Natural-number value of `interiorEmbed`. -/
theorem val_interiorEmbed {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n - 1))) :
    (interiorEmbed hn i : ℕ) = i.1 + 1 :=
  rfl

/-- `interiorEmbed` commutes with `Fin.rev`. -/
theorem interiorEmbed_rev {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n - 1))) :
    interiorEmbed hn (Fin.rev i) = Fin.rev (interiorEmbed hn i) := by
  apply Fin.ext
  simp only [val_interiorEmbed, Fin.val_rev]
  omega

/-- Every image of `interiorEmbed` is nonzero in `Fin (2 * n)`. -/
theorem interiorEmbed_ne_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n - 1))) :
    interiorEmbed hn i ≠ ⟨0, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_interiorEmbed] at hv
  omega

/-- Every image of `interiorEmbed` avoids the last element `Fin.rev 0` of `Fin (2 * n)`. -/
theorem interiorEmbed_ne_rev_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n - 1))) :
    interiorEmbed hn i ≠ Fin.rev ⟨0, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_interiorEmbed, Fin.val_rev] at hv
  omega

/-- Lifting a subset `K : Finset (Fin (2 * (n - 1)))` to the interior of `Fin (2 * n)`,
modeling `τ⁻¹(K)`. -/
def tauLift {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin (2 * (n - 1)))) : Finset (Fin (2 * n)) :=
  K.map (interiorEmbed hn)

/-- Definitional characterization of `tauLift`. -/
theorem tauLift_def {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin (2 * (n - 1)))) :
    tauLift hn K = K.map (interiorEmbed hn) :=
  rfl

/-- Membership characterization for `tauLift`. -/
theorem mem_tauLift {n : ℕ} (hn : 1 ≤ n) {K : Finset (Fin (2 * (n - 1)))}
    {x : Fin (2 * n)} : x ∈ tauLift hn K ↔ ∃ i ∈ K, interiorEmbed hn i = x :=
  Finset.mem_map

/-- Applied membership characterization for `tauLift`. -/
theorem mem_tauLift_apply {n : ℕ} (hn : 1 ≤ n) {K : Finset (Fin (2 * (n - 1)))}
    {i : Fin (2 * (n - 1))} : interiorEmbed hn i ∈ tauLift hn K ↔ i ∈ K :=
  Finset.mem_map' (interiorEmbed hn)

/-- `tauLift` preserves cardinality. -/
@[simp, grind =]
theorem card_tauLift {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin (2 * (n - 1)))) :
    (tauLift hn K).card = K.card :=
  Finset.card_map (interiorEmbed hn)

/-- `tauLift` commutes with taking the image under `Fin.rev`. -/
theorem tauLift_image_rev {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin (2 * (n - 1)))) :
    (tauLift hn K).image Fin.rev = tauLift hn (K.image Fin.rev) := by
  ext x
  simp only [Finset.mem_image, mem_tauLift]
  constructor
  · rintro ⟨y, ⟨i, hiK, rfl⟩, rfl⟩
    exact ⟨Fin.rev i, ⟨i, hiK, rfl⟩, interiorEmbed_rev hn i⟩
  · rintro ⟨j, ⟨i, hiK, rfl⟩, rfl⟩
    exact ⟨interiorEmbed hn i, ⟨i, hiK, rfl⟩, (interiorEmbed_rev hn i).symm⟩

/-- The element `0` never belongs to `tauLift hn K`. -/
theorem zero_notMem_tauLift {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin (2 * (n - 1)))) :
    (⟨0, by omega⟩ : Fin (2 * n)) ∉ tauLift hn K := by
  simp only [mem_tauLift, not_exists, not_and]
  intro i _ hi
  exact interiorEmbed_ne_zero hn i hi

/-- The last element `Fin.rev 0` never belongs to `tauLift hn K`. -/
theorem rev_zero_notMem_tauLift {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin (2 * (n - 1)))) :
    Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ tauLift hn K := by
  simp only [mem_tauLift, not_exists, not_and]
  intro i _ hi
  exact interiorEmbed_ne_rev_zero hn i hi

/-- The shift map `τ` taking a subset `I : Finset (Fin (2 * n))` to its preimage under
`interiorEmbed`. -/
noncomputable def tauMap {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin (2 * n))) :
    Finset (Fin (2 * (n - 1))) :=
  I.preimage (interiorEmbed hn) (interiorEmbed hn).injective.injOn

/-- Definitional characterization of `tauMap`. -/
theorem tauMap_def {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin (2 * n))) :
    tauMap hn I = I.preimage (interiorEmbed hn) (interiorEmbed hn).injective.injOn :=
  rfl

/-- Membership characterization for `tauMap`. -/
theorem mem_tauMap {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin (2 * n))} {i : Fin (2 * (n - 1))} :
    i ∈ tauMap hn I ↔ interiorEmbed hn i ∈ I :=
  Finset.mem_preimage

/-- `tauMap` is a left inverse to `tauLift`. -/
@[simp, grind =]
theorem tauMap_tauLift {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin (2 * (n - 1)))) :
    tauMap hn (tauLift hn K) = K :=
  Finset.preimage_map (interiorEmbed hn) K

/-- If `I` avoids `0` and `Fin.rev 0`, then `tauLift hn (tauMap hn I) = I`. -/
theorem tauLift_tauMap_of_subset {n : ℕ} (hn : 1 ≤ n) {I : Finset (Fin (2 * n))}
    (h0 : (⟨0, by omega⟩ : Fin (2 * n)) ∉ I)
    (hlast : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ I) :
    tauLift hn (tauMap hn I) = I := by
  ext x
  simp only [mem_tauLift, mem_tauMap]
  constructor
  · rintro ⟨i, hiI, rfl⟩
    exact hiI
  · intro hxI
    have hx0 : 0 < x.1 := by
      rcases Nat.eq_zero_or_pos x.1 with hxval | hxpos
      · exact absurd ((Fin.ext hxval : x = ⟨0, by omega⟩) ▸ hxI) h0
      · exact hxpos
    have hxlt : x.1 + 1 < 2 * n := by
      have hne : x ≠ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) := fun h ↦ hlast (h ▸ hxI)
      have hne_val : x.1 ≠ (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))).1 :=
        fun hv ↦ hne (Fin.ext hv)
      simp only [Fin.val_rev] at hne_val
      omega
    refine ⟨⟨x.1 - 1, by omega⟩, ?_, ?_⟩
    · have heq : interiorEmbed hn ⟨x.1 - 1, by omega⟩ = x := by
        apply Fin.ext
        simp only [val_interiorEmbed]
        omega
      simpa [heq] using hxI
    · apply Fin.ext
      simp only [val_interiorEmbed]
      omega

/-- `tauMap` commutes with taking the image under `Fin.rev`. -/
theorem tauMap_image_rev {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin (2 * n))) :
    (tauMap hn I).image Fin.rev = tauMap hn (I.image Fin.rev) := by
  ext i
  simp only [Finset.mem_image, mem_tauMap]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨interiorEmbed hn j, hj, (interiorEmbed_rev hn j).symm⟩
  · rintro ⟨y, hyI, hyi⟩
    refine ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
    have hrev : interiorEmbed hn (Fin.rev i) = y := by
      rw [interiorEmbed_rev hn i, ← hyi, Fin.rev_rev]
    exact hrev ▸ hyI

/-- The finset `\mathscr{B}_n` of proper admissible subsets of `Fin (2 * n)` avoiding both
endpoints `0` and `Fin.rev 0`. -/
def interiorAdmissibleSubsets (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  (properAdmissibleSubsets n).filter fun I ↦ ∀ i ∈ I, 0 < i.1 ∧ i.1 + 1 < 2 * n

/-- Filtering representation of `interiorAdmissibleSubsets`. -/
theorem interiorAdmissibleSubsets_def (n : ℕ) :
    interiorAdmissibleSubsets n =
      (properAdmissibleSubsets n).filter fun I ↦ ∀ i ∈ I, 0 < i.1 ∧ i.1 + 1 < 2 * n :=
  rfl

/-- Membership in `interiorAdmissibleSubsets n` when `NeZero n`. -/
@[simp, grind =]
theorem mem_interiorAdmissibleSubsets {n : ℕ} [NeZero n] {I : Finset (Fin (2 * n))} :
    I ∈ interiorAdmissibleSubsets n ↔
      IsProperAdmissible I ∧ (0 : Fin (2 * n)) ∉ I ∧ Fin.rev (0 : Fin (2 * n)) ∉ I := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [interiorAdmissibleSubsets_def, Finset.mem_filter, mem_properAdmissibleSubsets]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨fun h0 ↦ ?_, fun hrev ↦ ?_⟩
    · have hz := (h 0 h0).1
      simp only [Fin.val_zero] at hz
      omega
    · have hl := (h (Fin.rev 0) hrev).2
      simp only [Fin.val_rev, Fin.val_zero] at hl
      omega
  · rintro ⟨h0, hrev⟩ i hi
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hiz : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact h0 (hiz ▸ hi)
    · by_contra hge
      have hirev : i = Fin.rev 0 := Fin.ext (by simp only [Fin.val_rev, Fin.val_zero]; omega)
      exact hrev (hirev ▸ hi)

/-- Membership in `interiorAdmissibleSubsets n` for arbitrary `n`. -/
theorem mem_interiorAdmissibleSubsets_iff {n : ℕ} {I : Finset (Fin (2 * n))} :
    I ∈ interiorAdmissibleSubsets n ↔
      I ∈ properAdmissibleSubsets n ∧ ∀ i ∈ I, 0 < i.1 ∧ i.1 + 1 < 2 * n := by
  simp [interiorAdmissibleSubsets_def]

/-- Membership in `interiorAdmissibleSubsets n` under `1 ≤ n`. -/
theorem mem_interiorAdmissibleSubsets_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (Fin (2 * n))} :
    I ∈ interiorAdmissibleSubsets n ↔
      I ∈ properAdmissibleSubsets n ∧
        (⟨0, by omega⟩ : Fin (2 * n)) ∉ I ∧ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ I := by
  let _ : NeZero n := ⟨by omega⟩
  simp

/-- Characterization of `\mathscr{B}_n` via `tauMap` into `\mathscr{A}_{n-1}^\times`. -/
theorem tau_lemma_a {n : ℕ} (hn : 2 ≤ n) {I : Finset (Fin (2 * n))}
    (h0 : (⟨0, by omega⟩ : Fin (2 * n)) ∉ I)
    (hlast : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ I) :
    I ∈ interiorAdmissibleSubsets n ↔
      tauMap (by omega : 1 ≤ n) I ∈ properAdmissibleSubsets (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [mem_interiorAdmissibleSubsets_of_one_le hn1, mem_properAdmissibleSubsets,
    mem_properAdmissibleSubsets, isProperAdmissible_iff_disjoint (by omega : 1 ≤ 2 * n),
    isProperAdmissible_iff_disjoint (by omega : 1 ≤ 2 * (n - 1))]
  have hiff : Disjoint (I.image Fin.rev) I ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ I ∧ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ I ↔
      Disjoint (I.image Fin.rev) I :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0, hlast⟩⟩
  rw [hiff]
  have hlift : tauLift hn1 (tauMap hn1 I) = I := tauLift_tauMap_of_subset hn1 h0 hlast
  conv_lhs => rw [← hlift, tauLift_image_rev, tauLift_def, tauLift_def, Finset.disjoint_map]

/-- Characterization of `tauLift` landing in `\mathscr{B}_n`. -/
theorem tauLift_mem_interiorAdmissibleSubsets_iff {n : ℕ} (hn : 2 ≤ n)
    (K : Finset (Fin (2 * (n - 1)))) :
    tauLift (by omega : 1 ≤ n) K ∈ interiorAdmissibleSubsets n ↔
      K ∈ properAdmissibleSubsets (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [tau_lemma_a hn (zero_notMem_tauLift hn1 K) (rev_zero_notMem_tauLift hn1 K),
    tauMap_tauLift]

/-- Adjoining `0` or `Fin.rev 0` to `tauLift hn K` for `K ∈ \mathscr{A}_{n-1}^\times` yields an
element of `\mathscr{A}_n^\times`. -/
theorem tau_lemma_b {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin (2 * (n - 1)))}
    (hK : K ∈ properAdmissibleSubsets (n - 1)) :
    insert (⟨0, by omega⟩ : Fin (2 * n)) (tauLift (by omega : 1 ≤ n) K) ∈
        properAdmissibleSubsets n ∧
      insert (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))) (tauLift (by omega : 1 ≤ n) K) ∈
        properAdmissibleSubsets n := by
  have hn1 : 1 ≤ n := by omega
  have hL : IsProperAdmissible (tauLift hn1 K) := by
    have hB := (tauLift_mem_interiorAdmissibleSubsets_iff hn K).mpr hK
    exact mem_properAdmissibleSubsets.mp (mem_interiorAdmissibleSubsets_iff.mp hB).1
  rw [mem_properAdmissibleSubsets, mem_properAdmissibleSubsets]
  refine ⟨hL.insert (even_two_mul n) (rev_zero_notMem_tauLift hn1 K), ?_⟩
  have hrev_rev : Fin.rev (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))) ∉ tauLift hn1 K := by
    rw [Fin.rev_rev]
    exact zero_notMem_tauLift hn1 K
  exact hL.insert (even_two_mul n) hrev_rev

/-- Inserting an interior element `x` (avoiding `0` and `Fin.rev 0`) disjoint from `tauLift` and
its reflection preserves proper admissibility. -/
theorem tau_lemma_insert_interior {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin (2 * (n - 1)))}
    (hK : K ∈ properAdmissibleSubsets (n - 1)) {x : Fin (2 * n)}
    (hx0 : x ≠ ⟨0, by omega⟩) (hxlast : x ≠ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)))
    (hdisj : x ∉ tauLift (by omega : 1 ≤ n) K ∧ Fin.rev x ∉ tauLift (by omega : 1 ≤ n) K) :
    insert x (tauLift (by omega : 1 ≤ n) K) ∈ properAdmissibleSubsets n := by
  have hn1 : 1 ≤ n := by omega
  have hxpos : 0 < x.1 := by
    by_contra hle
    exact hx0 (Fin.ext (by simp only; omega))
  have hxlt : x.1 + 1 < 2 * n := by
    have hval : x.1 ≠ (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))).1 :=
      fun hv ↦ hxlast (Fin.ext hv)
    simp only [Fin.val_rev] at hval
    omega
  let y : Fin (2 * (n - 1)) := ⟨x.1 - 1, by omega⟩
  have hyx : interiorEmbed hn1 y = x := by
    apply Fin.ext
    simp only [val_interiorEmbed, y]
    omega
  have hy_not_rev : Fin.rev y ∉ K := by
    intro hmem
    have hrev_in : Fin.rev x ∈ tauLift hn1 K := by
      rw [mem_tauLift]
      refine ⟨Fin.rev y, hmem, ?_⟩
      rw [interiorEmbed_rev hn1 y, hyx]
    exact hdisj.2 hrev_in
  have hK_ins : insert y K ∈ properAdmissibleSubsets (n - 1) := by
    rw [mem_properAdmissibleSubsets] at hK ⊢
    exact hK.insert (even_two_mul (n - 1)) hy_not_rev
  have hins_lift : insert x (tauLift hn1 K) = tauLift hn1 (insert y K) := by
    rw [tauLift_def, tauLift_def, Finset.map_insert, hyx]
  have hB := (tauLift_mem_interiorAdmissibleSubsets_iff hn (insert y K)).mpr hK_ins
  have hmem : tauLift hn1 (insert y K) ∈ properAdmissibleSubsets n :=
    (mem_interiorAdmissibleSubsets_iff.mp hB).1
  exact hins_lift ▸ hmem

end Papers.arxiv_2610_05396
