module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.CohenGeneric
public import Papers.arxiv_2603_04693.Defs
public import Mathlib.Topology.InductiveDimension.Classes

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Polish

/-!
# Discrete Boundaries, Generic-Orbit Density Lemmas, and Smooth Action Lift

This module formalizes Section 8.1 (boundaries of rectangles in $\mathbb{Z}^n$, Lemmas
`lem:zr2` and `lem:nondeg`), the Cohen-forcing density and initial-condition ($p_0$) lemmas of
Section 8.2 and Section 9 for Borel nondegenerate regulated partitions of $F(2^{\mathbb{Z}^n})$,
and the smooth discrete $\mathbb{Z}^n$-action lift yielding a counterexample to the literal
universal form of Theorem `thm:main1` (Part 2) and Theorem `thm:hrp` in `arXiv:2603.04693v1`.

## Main declarations

- Standard generators and discrete $\mathbb{Z}$- and directional boundaries:
  `Papers.arxiv_2603_04693.stdGen`, `Papers.arxiv_2603_04693.mem_stdGen_iff`,
  `Papers.arxiv_2603_04693.intBoundaryDir`, `Papers.arxiv_2603_04693.intInteriorDir`,
  `Papers.arxiv_2603_04693.intBoundaryDirDiff`, `Papers.arxiv_2603_04693.intBoundaryZ`,
  `Papers.arxiv_2603_04693.intInteriorZ`,
  `Papers.arxiv_2603_04693.partBoundaryDir`, `Papers.arxiv_2603_04693.partInteriorDir`,
  `Papers.arxiv_2603_04693.partBoundaryDirDiff`, `Papers.arxiv_2603_04693.partBoundaryZ`,
  `Papers.arxiv_2603_04693.partInteriorZ`,
  `Papers.arxiv_2603_04693.intPartBoundaryDir`, `Papers.arxiv_2603_04693.intPartInteriorDir`,
  `Papers.arxiv_2603_04693.intPartBoundaryDirDiff`, `Papers.arxiv_2603_04693.intPartBoundaryZ`,
  `Papers.arxiv_2603_04693.intPartInteriorZ`.
- Section 8.1 lemmas:
  `Papers.arxiv_2603_04693.mem_genIntRect_iff_boxIcc_subset`,
  `Papers.arxiv_2603_04693.mem_intInteriorZ_iff_boxIcc_subset_boxIoo`,
  `Papers.arxiv_2603_04693.subset_intInteriorZ_iff_boxIcc_subset_boxIoo`,
  `Papers.arxiv_2603_04693.exists_orbit_mem_partBoundaryDirDiff`,
  `Papers.arxiv_2603_04693.nonempty_partBoundaryDirDiff`.
- Measurability and Baire-category Cohen-forcing generic-orbit lemmas (Sections 8.2 & 9):
  `Papers.arxiv_2603_04693.measurableSet_partInteriorDir`,
  `Papers.arxiv_2603_04693.measurableSet_partBoundaryDir`,
  `Papers.arxiv_2603_04693.measurableSet_partBoundaryDirDiff`,
  `Papers.arxiv_2603_04693.mem_residual_no_boundary_ray`,
  `Papers.arxiv_2603_04693.mem_residual_no_boundary_ray_all`,
  `Papers.arxiv_2603_04693.exists_greatest_boundary_segment_top`,
  `Papers.arxiv_2603_04693.exists_cond_filledStar_dim3`,
  `Papers.arxiv_2603_04693.exists_cond_initial_dimN`.
- Smooth discrete-action counterexample lift (Erratum 2):
  `Papers.arxiv_2603_04693.smoothLiftPartition`,
  `Papers.arxiv_2603_04693.isClopenRegulatedPartition_smoothLift`,
  `Papers.arxiv_2603_04693.isBorelRegulatedPartition_smoothLift`,
  `Papers.arxiv_2603_04693.isNondegenerate_smoothLift`,
  `Papers.arxiv_2603_04693.isMinimalActionPartition_smoothLift`,
  `Papers.arxiv_2603_04693.exists_smooth_borel_minimal_regulated_of_int`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 8.1: discrete $\mathbb{Z}$-boundary
    $\partial_{\mathbb{Z}}$, $\mathbb{Z}$-interior $\mathrm{Int}_{\mathbb{Z}}$, directional
    boundaries $\partial_v, \mathrm{Int}_v, \partial_{u \setminus v}$, cube-inclusion
    equivalences, and nonemptiness of $\partial_{u \setminus v} \mathcal{P}$ on every orbit.
  - Section 8.2 (`(\star)`, `(\filledstar)`): Cohen-forcing density ruling out infinite
    directional-boundary rays in generic orbits, and amalgamation of the centered cube condition
    $p_0$ on $[-s, s]^3 \cap \mathbb{Z}^3$.
  - Section 9: construction of the initial condition $p_0$ on $[-d_0, d_0]^n \cap \mathbb{Z}^n$
    forcing axis-aligned adjacent pairs in the same piece for all distinct $i \ne j$.

## Formalization Notes

- In Section 8.1, the inline display for $\partial_{\mathbb{Z}} A$ mentions only positive
  generators $e_i \cdot y \notin A$, whereas Lemma `lem:zr2` (2)–(3) requires both $\pm e_i$
  (i.e. $v \in \mathsf{S} = \{\pm e_i\}$). We define `intBoundaryZ` using `stdGen n` so that
  `lem:zr2` (1)–(3) hold verbatim.
- Theorem `thm:main1` (Part 2) and Theorem `thm:hrp` quantify universally over all free Borel
  $\mathbb{Z}^n$-actions on a ($0$-dimensional) Polish space;
  `exists_smooth_borel_minimal_regulated_of_int` shows that any nondegenerate minimal regulated
  partition of $\mathbb{Z}^n$ lifts to a clopen (hence Borel) nondegenerate minimal regulated
  partition on the smooth countable discrete $0$-dimensional Polish translation space
  $\mathbb{Z}^n$.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Filter Set TopologicalSpace
open Combinatorics.Grid (GenIntRect stdBasisVec)
open scoped Topology

local notation "FreeSpace " n:max => Descriptive.addFreePart Bool (Fin n → ℤ)

/-! ### 1. Standard Generators and Discrete Boundaries -/

section DiscreteBoundaries

/-- Standard generators $\mathsf{S} = \{\pm e_i \mid i \in \mathrm{Fin}\,n\}$ of $\mathbb{Z}^n$. -/
def stdGen (n : ℕ) : Finset (Fin n → ℤ) :=
  Finset.univ.image (stdBasisVec n) ∪ Finset.univ.image (fun i ↦ -stdBasisVec n i)

lemma stdGen_def (n : ℕ) :
    stdGen n = Finset.univ.image (stdBasisVec n) ∪ Finset.univ.image (fun i ↦ -stdBasisVec n i) :=
  by rfl

/-- Membership in `stdGen n`: $v \in \mathsf{S}$ iff $v = e_i$ or $v = -e_i$ for some $i$. -/
@[simp, grind =] lemma mem_stdGen_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ stdGen n ↔ ∃ i : Fin n, v = stdBasisVec n i ∨ v = -stdBasisVec n i := by
  rw [stdGen_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  exact ⟨by rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩); exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩],
    by rintro ⟨i, rfl | rfl⟩; exacts [Or.inl ⟨i, Finset.mem_univ i, rfl⟩,
      Or.inr ⟨i, Finset.mem_univ i, rfl⟩]⟩

lemma stdBasisVec_mem_stdGen {n : ℕ} (i : Fin n) : stdBasisVec n i ∈ stdGen n :=
  mem_stdGen_iff.mpr ⟨i, Or.inl rfl⟩

lemma neg_stdBasisVec_mem_stdGen {n : ℕ} (i : Fin n) : -stdBasisVec n i ∈ stdGen n :=
  mem_stdGen_iff.mpr ⟨i, Or.inr rfl⟩

lemma neg_mem_stdGen_iff {n : ℕ} {v : Fin n → ℤ} : -v ∈ stdGen n ↔ v ∈ stdGen n := by
  simp only [mem_stdGen_iff]
  exact ⟨by rintro ⟨i, h | h⟩; exacts [⟨i, Or.inr (neg_eq_iff_eq_neg.mp h)⟩,
    ⟨i, Or.inl (neg_inj.mp h)⟩],
    by rintro ⟨i, rfl | rfl⟩; exacts [⟨i, Or.inr rfl⟩, ⟨i, Or.inl (neg_neg _)⟩]⟩

lemma stdGen_ne_zero {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ stdGen n) : v ≠ 0 := by
  rcases mem_stdGen_iff.mp hv with ⟨i, rfl | rfl⟩
  · exact Combinatorics.Grid.stdBasisVec_ne_zero i
  · exact neg_ne_zero.mpr (Combinatorics.Grid.stdBasisVec_ne_zero i)

lemma mem_stdGen_iff_exists_coord_sign {n : ℕ} {v : Fin n → ℤ} :
    v ∈ stdGen n ↔ ∃ (i : Fin n) (s : ℤ), (s = 1 ∨ s = -1) ∧ v = s • stdBasisVec n i := by
  rw [mem_stdGen_iff]
  exact ⟨by rintro ⟨i, rfl | rfl⟩; exacts [⟨i, 1, Or.inl rfl, by simp⟩,
    ⟨i, -1, Or.inr rfl, by simp⟩],
    by rintro ⟨i, s, rfl | rfl, rfl⟩; exacts [⟨i, Or.inl (by simp)⟩, ⟨i, Or.inr (by simp)⟩]⟩

lemma stdGen_coord_ne_of_ne_pm {n : ℕ} {i j : Fin n} {su sv : ℤ}
    (hsu : su = 1 ∨ su = -1) (hsv : sv = 1 ∨ sv = -1)
    (hne : su • stdBasisVec n i ≠ sv • stdBasisVec n j)
    (hne_neg : su • stdBasisVec n i ≠ -(sv • stdBasisVec n j)) : i ≠ j := by
  intro hij; subst hij
  rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> simp at hne hne_neg

/-- Discrete $\mathbb{Z}$-boundary
$\partial_{\mathbb{Z}} A = \{x \in A \mid \exists v \in \mathsf{S},\; v +ᵥ x \notin A\}$. -/
def intBoundaryZ (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (A : Set X) : Set X :=
  {x ∈ A | ∃ v ∈ stdGen n, v +ᵥ x ∉ A}
lemma intBoundaryZ_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (A : Set X) :
    intBoundaryZ n A = {x ∈ A | ∃ v ∈ stdGen n, v +ᵥ x ∉ A} := by rfl

/-- Discrete $\mathbb{Z}$-interior
$\mathrm{Int}_{\mathbb{Z}}(A) = A \setminus \partial_{\mathbb{Z}} A$. -/
def intInteriorZ (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (A : Set X) : Set X :=
  A \ intBoundaryZ n A
lemma intInteriorZ_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (A : Set X) :
    intInteriorZ n A = A \ intBoundaryZ n A := by rfl

/-- Action-partition $\mathbb{Z}$-boundary $\partial_{\mathbb{Z}} \mathcal{P}$. -/
def partBoundaryZ (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (P : Set (Set X)) : Set X :=
  ⋃ A ∈ P, intBoundaryZ n A
lemma partBoundaryZ_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (P : Set (Set X)) :
    partBoundaryZ n P = ⋃ A ∈ P, intBoundaryZ n A := by rfl

/-- Action-partition $\mathbb{Z}$-interior $\mathrm{Int}_{\mathbb{Z}} \mathcal{P}$. -/
def partInteriorZ (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (P : Set (Set X)) : Set X :=
  ⋃ A ∈ P, intInteriorZ n A
lemma partInteriorZ_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (P : Set (Set X)) :
    partInteriorZ n P = ⋃ A ∈ P, intInteriorZ n A := by rfl

variable {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]

/-- Directional boundary $\partial_v A = \{x \in A \mid v +ᵥ x \notin A\}$. -/
def intBoundaryDir (v : Fin n → ℤ) (A : Set X) : Set X := {x ∈ A | v +ᵥ x ∉ A}
lemma intBoundaryDir_def (v : Fin n → ℤ) (A : Set X) :
    intBoundaryDir v A = {x ∈ A | v +ᵥ x ∉ A} := by rfl
@[simp, grind =] lemma mem_intBoundaryDir_iff {v : Fin n → ℤ} {A : Set X} {x : X} :
    x ∈ intBoundaryDir v A ↔ x ∈ A ∧ v +ᵥ x ∉ A := by rfl

/-- Directional interior $\mathrm{Int}_v(A) = \{x \in A \mid v +ᵥ x \in A\}$. -/
def intInteriorDir (v : Fin n → ℤ) (A : Set X) : Set X := {x ∈ A | v +ᵥ x ∈ A}
lemma intInteriorDir_def (v : Fin n → ℤ) (A : Set X) :
    intInteriorDir v A = {x ∈ A | v +ᵥ x ∈ A} := by rfl
@[simp, grind =] lemma mem_intInteriorDir_iff {v : Fin n → ℤ} {A : Set X} {x : X} :
    x ∈ intInteriorDir v A ↔ x ∈ A ∧ v +ᵥ x ∈ A := by rfl

lemma intBoundaryDir_union_intInteriorDir (v : Fin n → ℤ) (A : Set X) :
    intBoundaryDir v A ∪ intInteriorDir v A = A := by
  ext x; simp only [Set.mem_union, mem_intBoundaryDir_iff, mem_intInteriorDir_iff]; tauto

/-- Directional boundary difference
$\partial_{u \setminus v} A = \partial_u A \cap \mathrm{Int}_v(A)$. -/
def intBoundaryDirDiff (u v : Fin n → ℤ) (A : Set X) : Set X :=
  intBoundaryDir u A ∩ intInteriorDir v A
lemma intBoundaryDirDiff_def (u v : Fin n → ℤ) (A : Set X) :
    intBoundaryDirDiff u v A = intBoundaryDir u A ∩ intInteriorDir v A := by rfl
@[simp, grind =] lemma mem_intBoundaryDirDiff_iff {u v : Fin n → ℤ} {A : Set X} {x : X} :
    x ∈ intBoundaryDirDiff u v A ↔ x ∈ A ∧ u +ᵥ x ∉ A ∧ v +ᵥ x ∈ A := by
  simp only [intBoundaryDirDiff_def, Set.mem_inter_iff, mem_intBoundaryDir_iff,
    mem_intInteriorDir_iff]; tauto

lemma intBoundaryDirDiff_eq_sdiff (u v : Fin n → ℤ) (A : Set X) :
    intBoundaryDirDiff u v A = intBoundaryDir u A \ intBoundaryDir v A := by
  ext x; simp only [mem_intBoundaryDirDiff_iff, Set.mem_sdiff, mem_intBoundaryDir_iff]; tauto

@[simp, grind =] lemma mem_intBoundaryZ_iff {A : Set X} {x : X} :
    x ∈ intBoundaryZ n A ↔ x ∈ A ∧ ∃ v ∈ stdGen n, v +ᵥ x ∉ A := by rfl

@[simp, grind =] lemma mem_intInteriorZ_iff {A : Set X} {x : X} :
    x ∈ intInteriorZ n A ↔ x ∈ A ∧ ∀ v ∈ stdGen n, v +ᵥ x ∈ A := by
  simp only [intInteriorZ_def, Set.mem_sdiff, mem_intBoundaryZ_iff, not_and, not_exists, not_not]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩⟩

/-- Action-partition directional boundary $\partial_v \mathcal{P}$. -/
def partBoundaryDir (v : Fin n → ℤ) (P : Set (Set X)) : Set X := ⋃ A ∈ P, intBoundaryDir v A
lemma partBoundaryDir_def (v : Fin n → ℤ) (P : Set (Set X)) :
    partBoundaryDir v P = ⋃ A ∈ P, intBoundaryDir v A := by rfl
@[simp, grind =] lemma mem_partBoundaryDir_iff {v : Fin n → ℤ} {P : Set (Set X)} {x : X} :
    x ∈ partBoundaryDir v P ↔ ∃ A ∈ P, x ∈ A ∧ v +ᵥ x ∉ A := by
  simp only [partBoundaryDir_def, Set.mem_iUnion, mem_intBoundaryDir_iff, exists_prop]

/-- Action-partition directional interior $\mathrm{Int}_v \mathcal{P}$. -/
def partInteriorDir (v : Fin n → ℤ) (P : Set (Set X)) : Set X := ⋃ A ∈ P, intInteriorDir v A
lemma partInteriorDir_def (v : Fin n → ℤ) (P : Set (Set X)) :
    partInteriorDir v P = ⋃ A ∈ P, intInteriorDir v A := by rfl
@[simp, grind =] lemma mem_partInteriorDir_iff {v : Fin n → ℤ} {P : Set (Set X)} {x : X} :
    x ∈ partInteriorDir v P ↔ ∃ A ∈ P, x ∈ A ∧ v +ᵥ x ∈ A := by
  simp only [partInteriorDir_def, Set.mem_iUnion, mem_intInteriorDir_iff, exists_prop]

/-- Action-partition directional boundary difference $\partial_{u \setminus v} \mathcal{P}$. -/
def partBoundaryDirDiff (u v : Fin n → ℤ) (P : Set (Set X)) : Set X :=
  ⋃ A ∈ P, intBoundaryDirDiff u v A
lemma partBoundaryDirDiff_def (u v : Fin n → ℤ) (P : Set (Set X)) :
    partBoundaryDirDiff u v P = ⋃ A ∈ P, intBoundaryDirDiff u v A := by rfl
@[simp, grind =] lemma mem_partBoundaryDirDiff_iff {u v : Fin n → ℤ} {P : Set (Set X)} {x : X} :
    x ∈ partBoundaryDirDiff u v P ↔ ∃ A ∈ P, x ∈ A ∧ u +ᵥ x ∉ A ∧ v +ᵥ x ∈ A := by
  simp only [partBoundaryDirDiff_def, Set.mem_iUnion, mem_intBoundaryDirDiff_iff, exists_prop]

@[simp, grind =] lemma mem_partBoundaryZ_iff {P : Set (Set X)} {x : X} :
    x ∈ partBoundaryZ n P ↔ ∃ A ∈ P, x ∈ A ∧ ∃ v ∈ stdGen n, v +ᵥ x ∉ A := by
  simp only [partBoundaryZ_def, Set.mem_iUnion, mem_intBoundaryZ_iff, exists_prop]

@[simp, grind =] lemma mem_partInteriorZ_iff {P : Set (Set X)} {x : X} :
    x ∈ partInteriorZ n P ↔ ∃ A ∈ P, x ∈ A ∧ ∀ v ∈ stdGen n, v +ᵥ x ∈ A := by
  simp only [partInteriorZ_def, Set.mem_iUnion, mem_intInteriorZ_iff, exists_prop]

/-- For a partition `P` of `X`, `partBoundaryDir v P = (partInteriorDir v P)ᶜ`. -/
theorem partBoundaryDir_eq_compl_partInteriorDir {P : Set (Set X)}
    (hcov : ∀ x : X, ∃ A ∈ P, x ∈ A) (hdisj : P.PairwiseDisjoint id) (v : Fin n → ℤ) :
    partBoundaryDir v P = (partInteriorDir v P)ᶜ := by
  ext x; simp only [mem_partBoundaryDir_iff, Set.mem_compl_iff, mem_partInteriorDir_iff,
    not_exists, not_and]
  refine ⟨fun ⟨A, hAP, hxA, hvxA⟩ B hBP hxB hvxB ↦ ?_, fun h ↦ ?_⟩
  · have hAB : A = B := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hAP hBP hne) hxA hxB
    exact hvxA (hAB ▸ hvxB)
  · obtain ⟨A, hAP, hxA⟩ := hcov x; exact ⟨A, hAP, hxA, h A hAP hxA⟩

/-- For a partition `P` of `X`, `partInteriorDir v P = (partBoundaryDir v P)ᶜ`. -/
theorem partInteriorDir_eq_compl_partBoundaryDir {P : Set (Set X)}
    (hcov : ∀ x : X, ∃ A ∈ P, x ∈ A) (hdisj : P.PairwiseDisjoint id) (v : Fin n → ℤ) :
    partInteriorDir v P = (partBoundaryDir v P)ᶜ := by
  rw [partBoundaryDir_eq_compl_partInteriorDir hcov hdisj v, compl_compl]

/-- For a partition `P` of `X`,
`partBoundaryDirDiff u v P = partBoundaryDir u P ∩ partInteriorDir v P`. -/
theorem partBoundaryDirDiff_eq_inter {P : Set (Set X)} (hdisj : P.PairwiseDisjoint id)
    (u v : Fin n → ℤ) :
    partBoundaryDirDiff u v P = partBoundaryDir u P ∩ partInteriorDir v P := by
  ext x; simp only [mem_partBoundaryDirDiff_iff, Set.mem_inter_iff, mem_partBoundaryDir_iff,
    mem_partInteriorDir_iff]
  refine ⟨fun ⟨A, hAP, hxA, hux, hvx⟩ ↦ ⟨⟨A, hAP, hxA, hux⟩, ⟨A, hAP, hxA, hvx⟩⟩,
    fun ⟨⟨A, hAP, hxA, hux⟩, ⟨B, hBP, hxB, hvx⟩⟩ ↦ ?_⟩
  have hAB : A = B := by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hAP hBP hne) hxA hxB
  exact ⟨A, hAP, hxA, hux, hAB ▸ hvx⟩

/-- For a partition `P` of `X`, `partInteriorZ n P = (partBoundaryZ n P)ᶜ`. -/
theorem partInteriorZ_eq_compl_partBoundaryZ {P : Set (Set X)}
    (hcov : ∀ x : X, ∃ A ∈ P, x ∈ A) (hdisj : P.PairwiseDisjoint id) :
    partInteriorZ n P = (partBoundaryZ n P)ᶜ := by
  ext x; simp only [mem_partInteriorZ_iff, Set.mem_compl_iff, mem_partBoundaryZ_iff, not_exists,
    not_and]
  refine ⟨fun ⟨A, hAP, hxA, hall⟩ B hBP hxB v hv hvxB ↦ ?_, fun h ↦ ?_⟩
  · have hAB : A = B := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hAP hBP hne) hxA hxB
    exact hvxB (hAB ▸ hall v hv)
  · obtain ⟨A, hAP, hxA⟩ := hcov x
    exact ⟨A, hAP, hxA, fun v hv ↦ by by_contra hvxA; exact h A hAP hxA v hv hvxA⟩

/-- Directional boundary $\partial_v \mathcal{Q}$ of a rectangular partition $\mathcal{Q}$ of
$\mathbb{Z}^n$. -/
def intPartBoundaryDir (v : Fin n → ℤ) (Q : Set (GenIntRect n)) : Set (Fin n → ℤ) :=
  ⋃ R ∈ Q, intBoundaryDir v R.toSet
lemma intPartBoundaryDir_def (v : Fin n → ℤ) (Q : Set (GenIntRect n)) :
    intPartBoundaryDir v Q = ⋃ R ∈ Q, intBoundaryDir v R.toSet := by rfl
@[simp, grind =] lemma mem_intPartBoundaryDir_iff {v : Fin n → ℤ} {Q : Set (GenIntRect n)}
    {x : Fin n → ℤ} :
    x ∈ intPartBoundaryDir v Q ↔ ∃ R ∈ Q, x ∈ R.toSet ∧ v + x ∉ R.toSet := by
  simp only [intPartBoundaryDir_def, Set.mem_iUnion, mem_intBoundaryDir_iff, exists_prop,
    vadd_eq_add]

/-- Directional interior $\mathrm{Int}_v \mathcal{Q}$ of a rectangular partition $\mathcal{Q}$ of
$\mathbb{Z}^n$. -/
def intPartInteriorDir (v : Fin n → ℤ) (Q : Set (GenIntRect n)) : Set (Fin n → ℤ) :=
  ⋃ R ∈ Q, intInteriorDir v R.toSet
lemma intPartInteriorDir_def (v : Fin n → ℤ) (Q : Set (GenIntRect n)) :
    intPartInteriorDir v Q = ⋃ R ∈ Q, intInteriorDir v R.toSet := by rfl
@[simp, grind =] lemma mem_intPartInteriorDir_iff {v : Fin n → ℤ} {Q : Set (GenIntRect n)}
    {x : Fin n → ℤ} :
    x ∈ intPartInteriorDir v Q ↔ ∃ R ∈ Q, x ∈ R.toSet ∧ v + x ∈ R.toSet := by
  simp only [intPartInteriorDir_def, Set.mem_iUnion, mem_intInteriorDir_iff, exists_prop,
    vadd_eq_add]

/-- Directional boundary difference $\partial_{u \setminus v} \mathcal{Q}$ of a rectangular
partition $\mathcal{Q}$ of $\mathbb{Z}^n$. -/
def intPartBoundaryDirDiff (u v : Fin n → ℤ) (Q : Set (GenIntRect n)) : Set (Fin n → ℤ) :=
  ⋃ R ∈ Q, intBoundaryDirDiff u v R.toSet
lemma intPartBoundaryDirDiff_def (u v : Fin n → ℤ) (Q : Set (GenIntRect n)) :
    intPartBoundaryDirDiff u v Q = ⋃ R ∈ Q, intBoundaryDirDiff u v R.toSet := by rfl
@[simp, grind =] lemma mem_intPartBoundaryDirDiff_iff {u v : Fin n → ℤ} {Q : Set (GenIntRect n)}
    {x : Fin n → ℤ} :
    x ∈ intPartBoundaryDirDiff u v Q ↔ ∃ R ∈ Q, x ∈ R.toSet ∧ u + x ∉ R.toSet ∧ v + x ∈ R.toSet :=
  by simp only [intPartBoundaryDirDiff_def, Set.mem_iUnion, mem_intBoundaryDirDiff_iff,
    exists_prop, vadd_eq_add]

/-- $\mathbb{Z}$-boundary $\partial_{\mathbb{Z}} \mathcal{Q}$ of a rectangular partition
$\mathcal{Q}$ of $\mathbb{Z}^n$. -/
def intPartBoundaryZ (Q : Set (GenIntRect n)) : Set (Fin n → ℤ) :=
  ⋃ R ∈ Q, intBoundaryZ n R.toSet
lemma intPartBoundaryZ_def (Q : Set (GenIntRect n)) :
    intPartBoundaryZ Q = ⋃ R ∈ Q, intBoundaryZ n R.toSet := by rfl
@[simp, grind =] lemma mem_intPartBoundaryZ_iff {Q : Set (GenIntRect n)} {x : Fin n → ℤ} :
    x ∈ intPartBoundaryZ Q ↔ ∃ R ∈ Q, x ∈ R.toSet ∧ ∃ v ∈ stdGen n, v + x ∉ R.toSet := by
  simp only [intPartBoundaryZ_def, Set.mem_iUnion, mem_intBoundaryZ_iff, exists_prop, vadd_eq_add]

/-- $\mathbb{Z}$-interior $\mathrm{Int}_{\mathbb{Z}} \mathcal{Q}$ of a rectangular partition
$\mathcal{Q}$ of $\mathbb{Z}^n$. -/
def intPartInteriorZ (Q : Set (GenIntRect n)) : Set (Fin n → ℤ) :=
  ⋃ R ∈ Q, intInteriorZ n R.toSet
lemma intPartInteriorZ_def (Q : Set (GenIntRect n)) :
    intPartInteriorZ Q = ⋃ R ∈ Q, intInteriorZ n R.toSet := by rfl
@[simp, grind =] lemma mem_intPartInteriorZ_iff {Q : Set (GenIntRect n)} {x : Fin n → ℤ} :
    x ∈ intPartInteriorZ Q ↔ ∃ R ∈ Q, x ∈ R.toSet ∧ ∀ v ∈ stdGen n, v + x ∈ R.toSet := by
  simp only [intPartInteriorZ_def, Set.mem_iUnion, mem_intInteriorZ_iff, exists_prop, vadd_eq_add]

private lemma orbit_map_injective (hfree : IsFreeAddAction n X) (x : X) :
    Function.Injective (fun k : Fin n → ℤ ↦ k +ᵥ x) := by
  rw [isFreeAddAction_def] at hfree; intro k₁ k₂ h
  have h0 : (-k₂ + k₁) +ᵥ x = x := by rw [add_vadd, neg_vadd_eq_iff]; exact h
  simpa [add_assoc] using congr_arg (k₂ + ·) (hfree (-k₂ + k₁) x h0)

/-- Orbit dictionary for `intPartInteriorDir`: $g \in \mathrm{Int}_v(\mathcal{P}_{[x]})$ iff
$g +ᵥ x \in \mathrm{Int}_v(\mathcal{P})$. -/
theorem mem_intPartInteriorDir_orbitIntPartition_iff (hfree : IsFreeAddAction n X)
    {P : Set (Set X)} (hP : IsActionRegulatedPartition n P) (x : X) (v g : Fin n → ℤ) :
    g ∈ intPartInteriorDir v (orbitIntPartition n x P) ↔ g +ᵥ x ∈ partInteriorDir v P := by
  have hP' := isActionRegulatedPartition_def n P ▸ hP
  have hQ := isIntRectPartition_def _ ▸ isIntRectPartition_orbitIntPartition hfree hP x
  have hinj := orbit_map_injective hfree x
  rw [mem_intPartInteriorDir_iff, mem_partInteriorDir_iff]
  constructor
  · rintro ⟨R, hR, hgR, hvgR⟩
    exact ⟨(fun k : Fin n → ℤ ↦ k +ᵥ x) '' R.toSet, mem_orbitIntPartition_iff.mp hR,
      ⟨g, hgR, rfl⟩, ⟨v + g, hvgR, by dsimp only; rw [add_vadd]⟩⟩
  · rintro ⟨A, hAP, hgxA, hvgxA⟩
    obtain ⟨R, hR, hgR⟩ := hQ.1 g
    have hRmem : (fun k : Fin n → ℤ ↦ k +ᵥ x) '' R.toSet ∈ P := mem_orbitIntPartition_iff.mp hR
    have hAeq : (fun k : Fin n → ℤ ↦ k +ᵥ x) '' R.toSet = A := by
      by_contra hne; exact Set.disjoint_left.mp (hP'.2.1 hRmem hAP hne) ⟨g, hgR, rfl⟩ hgxA
    rw [← hAeq] at hvgxA; rcases hvgxA with ⟨k, hkR, hkx⟩
    have hkeq : k = v + g := hinj (by simpa [add_vadd] using hkx)
    exact ⟨R, hR, hgR, hkeq ▸ hkR⟩

/-- Orbit dictionary for `intPartBoundaryDir`: $g \in \partial_v(\mathcal{P}_{[x]})$ iff
$g +ᵥ x \in \partial_v(\mathcal{P})$. -/
theorem mem_intPartBoundaryDir_orbitIntPartition_iff (hfree : IsFreeAddAction n X)
    {P : Set (Set X)} (hP : IsActionRegulatedPartition n P) (x : X) (v g : Fin n → ℤ) :
    g ∈ intPartBoundaryDir v (orbitIntPartition n x P) ↔ g +ᵥ x ∈ partBoundaryDir v P := by
  have hP' := isActionRegulatedPartition_def n P ▸ hP
  have hQ := isIntRectPartition_def _ ▸ isIntRectPartition_orbitIntPartition hfree hP x
  have hcomplQ : g ∈ intPartBoundaryDir v (orbitIntPartition n x P) ↔
      g ∉ intPartInteriorDir v (orbitIntPartition n x P) := by
    simp only [mem_intPartBoundaryDir_iff, mem_intPartInteriorDir_iff, not_exists, not_and]
    refine ⟨fun ⟨R, hRQ, hgR, hvgR⟩ S hSQ hgS hvgS ↦ ?_, fun h ↦ ?_⟩
    · have hRS : R = S := by
        by_contra hne; exact Set.disjoint_left.mp (hQ.2 hRQ hSQ hne) hgR hgS
      exact hvgR (hRS ▸ hvgS)
    · obtain ⟨R, hRQ, hgR⟩ := hQ.1 g; exact ⟨R, hRQ, hgR, h R hRQ hgR⟩
  rw [hcomplQ, mem_intPartInteriorDir_orbitIntPartition_iff hfree hP x v g,
    partBoundaryDir_eq_compl_partInteriorDir hP'.1 hP'.2.1 v, Set.mem_compl_iff]

/-- Orbit dictionary for `intPartBoundaryDirDiff`:
$g \in \partial_{u \setminus v}(\mathcal{P}_{[x]})$ iff
$g +ᵥ x \in \partial_{u \setminus v}(\mathcal{P})$. -/
theorem mem_intPartBoundaryDirDiff_orbitIntPartition_iff (hfree : IsFreeAddAction n X)
    {P : Set (Set X)} (hP : IsActionRegulatedPartition n P) (x : X) (u v g : Fin n → ℤ) :
    g ∈ intPartBoundaryDirDiff u v (orbitIntPartition n x P) ↔
      g +ᵥ x ∈ partBoundaryDirDiff u v P := by
  have hP' := isActionRegulatedPartition_def n P ▸ hP
  have hQ := isIntRectPartition_def _ ▸ isIntRectPartition_orbitIntPartition hfree hP x
  have hsplit : g ∈ intPartBoundaryDirDiff u v (orbitIntPartition n x P) ↔
      g ∈ intPartBoundaryDir u (orbitIntPartition n x P) ∧
        g ∈ intPartInteriorDir v (orbitIntPartition n x P) := by
    simp only [mem_intPartBoundaryDirDiff_iff, mem_intPartBoundaryDir_iff,
      mem_intPartInteriorDir_iff]
    refine ⟨fun ⟨R, hRQ, hgR, hugR, hvgR⟩ ↦ ⟨⟨R, hRQ, hgR, hugR⟩, ⟨R, hRQ, hgR, hvgR⟩⟩,
      fun ⟨⟨R, hRQ, hgR, hugR⟩, ⟨S, hSQ, hgS, hvgS⟩⟩ ↦ ?_⟩
    have hRS : R = S := by
      by_contra hne; exact Set.disjoint_left.mp (hQ.2 hRQ hSQ hne) hgR hgS
    exact ⟨R, hRQ, hgR, hugR, hRS ▸ hvgS⟩
  rw [hsplit, mem_intPartBoundaryDir_orbitIntPartition_iff hfree hP x u g,
    mem_intPartInteriorDir_orbitIntPartition_iff hfree hP x v g,
    partBoundaryDirDiff_eq_inter hP'.2.1 u v, Set.mem_inter_iff]

end DiscreteBoundaries

/-! ### 2. Lemma `lem:zr2` and Lemma `lem:nondeg` (Section 8.1) -/

section Section81Lemmas

/-- Coordinatewise characterization of `intInteriorZ n P.toSet` for `P : GenIntRect n`:
$x \in \mathrm{Int}_{\mathbb{Z}}(P)$ iff $P.\mathrm{lower}_i < x_i < P.\mathrm{upper}_i$ for
all $i$. -/
theorem mem_intInteriorZ_genIntRect_iff {n : ℕ} {P : GenIntRect n} {x : Fin n → ℤ} :
    x ∈ intInteriorZ n P.toSet ↔ ∀ i : Fin n, P.lower i < x i ∧ x i < P.upper i := by
  rw [mem_intInteriorZ_iff]
  constructor
  · rintro ⟨_, hall⟩ i
    have hpos := hall (stdBasisVec n i) (stdBasisVec_mem_stdGen i) i
    have hneg := hall (-stdBasisVec n i) (neg_stdBasisVec_mem_stdGen i) i
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Combinatorics.Grid.stdBasisVec_self]
      at hpos hneg
    omega
  · intro h
    refine ⟨fun i ↦ ⟨(h i).1.le, (h i).2.le⟩, fun v hv j ↦ ?_⟩
    rcases mem_stdGen_iff.mp hv with ⟨i, rfl | rfl⟩
    · simp only [vadd_eq_add, Pi.add_apply, Combinatorics.Grid.stdBasisVec_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; have := h j; omega
      · simp only [hji, ↓reduceIte]; have := h j; omega
    · simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Combinatorics.Grid.stdBasisVec_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; have := h j; omega
      · simp only [hji, ↓reduceIte]; have := h j; omega

/-- Lemma `lem:zr2` (1): for a rectangle $P$ in $\mathbb{Z}^n$ and $x \in \mathbb{Z}^n$,
$x \in P$ if and only if $C_x \subseteq C_P$. -/
theorem mem_genIntRect_iff_boxIcc_subset {n : ℕ} (P : GenIntRect n) (x : Fin n → ℤ) :
    x ∈ P.toSet ↔ Box.Icc (intPointCube x) ⊆ Box.Icc (intRectCube P) := by
  constructor
  · intro hx y hy
    rw [mem_boxIcc_iff] at hy ⊢; intro i
    have hxi := hx i; have hyi := hy i
    simp only [intPointCube_lower, intPointCube_upper] at hyi
    simp only [intRectCube_lower, intRectCube_upper]
    have hlo : (P.lower i : ℝ) ≤ (x i : ℝ) := Int.cast_le.mpr hxi.1
    have hup : (x i : ℝ) ≤ (P.upper i : ℝ) := Int.cast_le.mpr hxi.2
    constructor <;> linarith
  · intro hsub i
    have hcent : (fun j : Fin n ↦ (x j : ℝ)) ∈ Box.Icc (intPointCube x) :=
      mem_boxIcc_iff.mpr fun j ↦ by
        simp only [intPointCube_lower, intPointCube_upper]; constructor <;> linarith
    have hmem := mem_boxIcc_iff.mp (hsub hcent) i
    simp only [intRectCube_lower, intRectCube_upper] at hmem
    have hloZ : P.lower i < x i + 1 := by exact_mod_cast (show (P.lower i : ℝ) < (x i : ℝ) + 1 by
      linarith)
    have hupZ : x i < P.upper i + 1 := by exact_mod_cast (show (x i : ℝ) < (P.upper i : ℝ) + 1 by
      linarith)
    omega

/-- Lemma `lem:zr2` (2): for a rectangle $P$ in $\mathbb{Z}^n$ and $x \in \mathbb{Z}^n$,
$x \in \mathrm{Int}_{\mathbb{Z}}(P)$ if and only if $C_x \subseteq \mathrm{Int}(C_P)$. -/
theorem mem_intInteriorZ_iff_boxIcc_subset_boxIoo {n : ℕ} (P : GenIntRect n) (x : Fin n → ℤ) :
    x ∈ intInteriorZ n P.toSet ↔ Box.Icc (intPointCube x) ⊆ Box.Ioo (intRectCube P) := by
  rw [mem_intInteriorZ_genIntRect_iff]
  constructor
  · intro h y hy
    rw [mem_boxIcc_iff] at hy; rw [mem_boxIoo_iff]; intro i
    have hxi := h i; have hyi := hy i
    simp only [intPointCube_lower, intPointCube_upper] at hyi
    simp only [intRectCube_lower, intRectCube_upper]
    have hlo : (P.lower i : ℝ) < (x i : ℝ) := Int.cast_lt.mpr hxi.1
    have hup : (x i : ℝ) < (P.upper i : ℝ) := Int.cast_lt.mpr hxi.2
    constructor <;> linarith
  · intro hsub i
    have hlo_pt : (fun j : Fin n ↦ (x j : ℝ) - 1 / 2) ∈ Box.Icc (intPointCube x) :=
      mem_boxIcc_iff.mpr fun j ↦ by
        simp only [intPointCube_lower, intPointCube_upper]; constructor <;> linarith
    have hup_pt : (fun j : Fin n ↦ (x j : ℝ) + 1 / 2) ∈ Box.Icc (intPointCube x) :=
      mem_boxIcc_iff.mpr fun j ↦ by
        simp only [intPointCube_lower, intPointCube_upper]; constructor <;> linarith
    have h1 := (mem_boxIoo_iff.mp (hsub hlo_pt) i).1
    have h2 := (mem_boxIoo_iff.mp (hsub hup_pt) i).2
    simp only [intRectCube_lower, intRectCube_upper] at h1 h2
    exact ⟨by exact_mod_cast (show (P.lower i : ℝ) < (x i : ℝ) by linarith),
      by exact_mod_cast (show (x i : ℝ) < (P.upper i : ℝ) by linarith)⟩

/-- Lemma `lem:zr2` (3): for rectangles $P, Q$ in $\mathbb{Z}^n$,
$P \subseteq \mathrm{Int}_{\mathbb{Z}}(Q)$ if and only if $C_P \subseteq \mathrm{Int}(C_Q)$. -/
theorem subset_intInteriorZ_iff_boxIcc_subset_boxIoo {n : ℕ} (P Q : GenIntRect n) :
    P.toSet ⊆ intInteriorZ n Q.toSet ↔ Box.Icc (intRectCube P) ⊆ Box.Ioo (intRectCube Q) := by
  rw [boxIcc_intRectCube_eq_biUnion, Set.iUnion₂_subset_iff]
  exact forall₂_congr fun x _ ↦ mem_intInteriorZ_iff_boxIcc_subset_boxIoo Q x

/-- Lemma `lem:nondeg` (orbitwise version): for any nondegenerate regulated partition `P` of a
free $\mathbb{Z}^n$-action on `X`, any $x \in X$, and any $u, v \in \mathsf{S}$ with
$u \ne \pm v$, there exists $g \in \mathbb{Z}^n$ with
$g +ᵥ x \in \partial_{u \setminus v} \mathcal{P}$. -/
theorem exists_orbit_mem_partBoundaryDirDiff {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (hfree : IsFreeAddAction n X) {P : Set (Set X)} (hP : IsActionRegulatedPartition n P)
    (hnd : IsNondegenerateActionPartition n P) (x : X) {u v : Fin n → ℤ}
    (hu : u ∈ stdGen n) (hv : v ∈ stdGen n) (hne : u ≠ v) (hne_neg : u ≠ -v) :
    ∃ g : Fin n → ℤ, g +ᵥ x ∈ partBoundaryDirDiff u v P := by
  have hP' := isActionRegulatedPartition_def n P ▸ hP
  have hnd' := isNondegenerateActionPartition_def n P ▸ hnd
  rcases mem_stdGen_iff_exists_coord_sign.mp hu with ⟨iu, su, hsu, rfl⟩
  rcases mem_stdGen_iff_exists_coord_sign.mp hv with ⟨iv, sv, hsv, rfl⟩
  have hiu_ne_iv : iu ≠ iv := stdGen_coord_ne_of_ne_pm hsu hsv hne hne_neg
  obtain ⟨g₀, A, hAP, hg₀A, hevg₀A⟩ := hnd' x iv
  have hQ := isIntRectPartition_def _ ▸ isIntRectPartition_orbitIntPartition hfree hP x
  obtain ⟨R, hRQ, hg₀R⟩ := hQ.1 g₀
  have hRmem : (fun k : Fin n → ℤ ↦ k +ᵥ x) '' R.toSet ∈ P := mem_orbitIntPartition_iff.mp hRQ
  have hAeq : (fun k : Fin n → ℤ ↦ k +ᵥ x) '' R.toSet = A := by
    by_contra hneA; exact Set.disjoint_left.mp (hP'.2.1 hRmem hAP hneA) ⟨g₀, hg₀R, rfl⟩ hg₀A
  rw [← hAeq] at hevg₀A
  rcases hevg₀A with ⟨k₁, hk₁R, hk₁x⟩
  have hstep_iv : stdBasisVec n iv + g₀ ∈ R.toSet := (orbit_map_injective hfree x hk₁x) ▸ hk₁R
  have hlen_iv : R.lower iv < R.upper iv := by
    have h1 := hg₀R iv; have h2 := hstep_iv iv
    simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_self] at h2; omega
  let g : Fin n → ℤ := fun j ↦
    if j = iu then (if su = 1 then R.upper iu else R.lower iu)
    else if j = iv then (if sv = 1 then R.lower iv else R.upper iv)
    else R.lower j
  have hgR : g ∈ R.toSet := fun j ↦ by
    dsimp [g]
    by_cases hju : j = iu
    · subst hju; simp only [↓reduceIte]
      split_ifs <;> exact ⟨by have := R.le j; omega, by have := R.le j; omega⟩
    · simp only [hju, ↓reduceIte]
      by_cases hjv : j = iv
      · subst hjv; simp only [↓reduceIte]
        split_ifs <;> exact ⟨by have := R.le j; omega, by have := R.le j; omega⟩
      · simp only [hjv, ↓reduceIte]; exact ⟨le_rfl, R.le j⟩
  have hugR : su • stdBasisVec n iu + g ∉ R.toSet := fun hmem ↦ by
    have hi := hmem iu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_self,
      mul_one, g, ↓reduceIte] at hi
    rcases hsu with rfl | rfl <;> simp at hi
  have hvgR : sv • stdBasisVec n iv + g ∈ R.toSet := fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_apply]
    by_cases hjv : j = iv
    · subst hjv; have hjne : j ≠ iu := hiu_ne_iv.symm
      simp only [↓reduceIte, mul_one, g, hjne]; rcases hsv with rfl | rfl <;> simp <;> omega
    · simp only [hjv, ↓reduceIte, mul_zero, zero_add]; exact hgR j
  exact ⟨g, (mem_intPartBoundaryDirDiff_orbitIntPartition_iff hfree hP x _ _ g).mp <|
    mem_intPartBoundaryDirDiff_iff.mpr ⟨R, hRQ, hgR, hugR, hvgR⟩⟩

/-- Lemma `lem:nondeg`: for a nondegenerate regulated partition `P` of $F(2^{\mathbb{Z}^n})$ and
any $u, v \in \mathsf{S}$ with $u \ne \pm v$, $\partial_{u \setminus v} \mathcal{P}$ is
nonempty. -/
theorem nonempty_partBoundaryDirDiff {n : ℕ} {P : Set (Set (FreeSpace n))}
    (hP : IsActionRegulatedPartition n P) (hnd : IsNondegenerateActionPartition n P)
    {u v : Fin n → ℤ} (hu : u ∈ stdGen n) (hv : v ∈ stdGen n) (hne : u ≠ v) (hne_neg : u ≠ -v) :
    (partBoundaryDirDiff u v P).Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (FreeSpace n))
  obtain ⟨g, hg⟩ := exists_orbit_mem_partBoundaryDirDiff
    (isFreeAddAction_addFreePart n) hP hnd x hu hv hne hne_neg
  exact ⟨g +ᵥ x, hg⟩

end Section81Lemmas

/-! ### 3. Measurability and Cohen-Forcing Generic-Orbit Lemmas (Sections 8.2 & 9) -/

section GenericOrbitForcing

/-- If `P` is a Borel regulated partition of `X`, then `partInteriorDir v P` is measurable. -/
theorem measurableSet_partInteriorDir {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] {P : Set (Set X)} (hP : IsBorelRegulatedPartition n P)
    (v : Fin n → ℤ) :
    MeasurableSet (partInteriorDir v P) := by
  have hP' := isBorelRegulatedPartition_def n P ▸ hP
  have heq : partInteriorDir v P = {x : X | ∃ A ∈ P, x ∈ A ∧ v +ᵥ x ∈ A} := by
    ext x; exact mem_partInteriorDir_iff
  rw [heq]; exact hP'.2 v

/-- If `P` is a Borel regulated partition of `X`, then `partBoundaryDir v P` is measurable. -/
theorem measurableSet_partBoundaryDir {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] {P : Set (Set X)} (hP : IsBorelRegulatedPartition n P)
    (v : Fin n → ℤ) :
    MeasurableSet (partBoundaryDir v P) := by
  have hact := isActionRegulatedPartition_def n P ▸ (isBorelRegulatedPartition_def n P ▸ hP).1
  rw [partBoundaryDir_eq_compl_partInteriorDir hact.1 hact.2.1 v]
  exact (measurableSet_partInteriorDir hP v).compl

/-- If `P` is a Borel regulated partition of `X`, then `partBoundaryDirDiff u v P` is
measurable. -/
theorem measurableSet_partBoundaryDirDiff {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] {P : Set (Set X)} (hP : IsBorelRegulatedPartition n P)
    (u v : Fin n → ℤ) :
    MeasurableSet (partBoundaryDirDiff u v P) := by
  have hact := isActionRegulatedPartition_def n P ▸ (isBorelRegulatedPartition_def n P ▸ hP).1
  rw [partBoundaryDirDiff_eq_inter hact.2.1 u v]
  exact (measurableSet_partBoundaryDir hP u).inter (measurableSet_partInteriorDir hP v)

/-- If `P` is a Borel regulated partition of `X`, then `partBoundaryZ n P` is measurable. -/
theorem measurableSet_partBoundaryZ {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] {P : Set (Set X)} (hP : IsBorelRegulatedPartition n P) :
    MeasurableSet (partBoundaryZ n P) := by
  have heq : partBoundaryZ n P = ⋃ v ∈ stdGen n, partBoundaryDir v P := by
    ext x; simp only [mem_partBoundaryZ_iff, Set.mem_iUnion, mem_partBoundaryDir_iff, exists_prop]
    exact ⟨fun ⟨A, hAP, hxA, v, hv, hvx⟩ ↦ ⟨v, hv, A, hAP, hxA, hvx⟩,
      fun ⟨v, hv, A, hAP, hxA, hvx⟩ ↦ ⟨A, hAP, hxA, v, hv, hvx⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion (stdGen n) fun v _ ↦ measurableSet_partBoundaryDir hP v

/-- If `P` is a Borel regulated partition of `X`, then `partInteriorZ n P` is measurable. -/
theorem measurableSet_partInteriorZ {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] {P : Set (Set X)} (hP : IsBorelRegulatedPartition n P) :
    MeasurableSet (partInteriorZ n P) := by
  have hact := isActionRegulatedPartition_def n P ▸ (isBorelRegulatedPartition_def n P ▸ hP).1
  rw [partInteriorZ_eq_compl_partBoundaryZ hact.1 hact.2.1]
  exact (measurableSet_partBoundaryZ hP).compl

/-- In any nondegenerate regulated partition `P` of `X`, every orbit meets `partInteriorDir u P`
for every $u \in \mathsf{S}$. -/
theorem exists_orbit_mem_partInteriorDir {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    {P : Set (Set X)} (hnd : IsNondegenerateActionPartition n P) (x : X)
    {u : Fin n → ℤ} (hu : u ∈ stdGen n) :
    ∃ g : Fin n → ℤ, g +ᵥ x ∈ partInteriorDir u P := by
  have hnd' := isNondegenerateActionPartition_def n P ▸ hnd
  rcases mem_stdGen_iff.mp hu with ⟨i, rfl | rfl⟩
  · obtain ⟨g, A, hAP, hgA, hgeA⟩ := hnd' x i
    exact ⟨g, mem_partInteriorDir_iff.mpr ⟨A, hAP, hgA, by rwa [← add_vadd]⟩⟩
  · obtain ⟨g, A, hAP, hgA, hgeA⟩ := hnd' x i
    refine ⟨stdBasisVec n i + g, mem_partInteriorDir_iff.mpr ⟨A, hAP, hgeA, ?_⟩⟩
    rw [← add_vadd, neg_add_cancel_left]; exact hgA

/-- For any Borel nondegenerate regulated partition `P` of $F(2^{\mathbb{Z}^n})$ and any
$u \in \mathsf{S}$, some Cohen condition forces `partInteriorDir u P`. -/
theorem exists_forces_partInteriorDir {n : ℕ} {P : Set (Set (FreeSpace n))}
    (hP : IsBorelRegulatedPartition n P) (hnd : IsNondegenerateActionPartition n P)
    {u : Fin n → ℤ} (hu : u ∈ stdGen n) :
    ∃ q : CohenCond n, Forces q (partInteriorDir u P) := by
  refine exists_forces_of_exists_freeShift_mem_residual
    (measurableSet_partInteriorDir hP u).baireMeasurableSet <|
    Filter.Eventually.of_forall fun x ↦ ?_
  obtain ⟨g, hg⟩ := exists_orbit_mem_partInteriorDir hnd x hu
  exact ⟨g, by rwa [← Descriptive.vadd_addFreePart_eq_freeShift]⟩

/-- For any Borel nondegenerate regulated partition `P` of $F(2^{\mathbb{Z}^n})$ and any
$u, v \in \mathsf{S}$ with $u \ne \pm v$, some Cohen condition forces
`partBoundaryDirDiff u v P`. -/
theorem exists_forces_partBoundaryDirDiff {n : ℕ} {P : Set (Set (FreeSpace n))}
    (hP : IsBorelRegulatedPartition n P) (hnd : IsNondegenerateActionPartition n P)
    {u v : Fin n → ℤ} (hu : u ∈ stdGen n) (hv : v ∈ stdGen n) (hne : u ≠ v) (hne_neg : u ≠ -v) :
    ∃ q : CohenCond n, Forces q (partBoundaryDirDiff u v P) := by
  have hP' := isBorelRegulatedPartition_def n P ▸ hP
  refine exists_forces_of_exists_freeShift_mem_residual
    (measurableSet_partBoundaryDirDiff hP u v).baireMeasurableSet <|
    Filter.Eventually.of_forall fun x ↦ ?_
  obtain ⟨g, hg⟩ := exists_orbit_mem_partBoundaryDirDiff
    (isFreeAddAction_addFreePart n) hP'.1 hnd x hu hv hne hne_neg
  exact ⟨g, by rwa [← Descriptive.vadd_addFreePart_eq_freeShift]⟩

private lemma infinite_ray_intVec {n : ℕ} (a : Fin n → ℤ) {w : Fin n → ℤ} (hw : w ≠ 0) :
    (Set.range fun k : ℕ ↦ a + (k : ℤ) • w).Infinite := by
  refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
  have h1 : ((k₁ : ℤ) - (k₂ : ℤ)) • w = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
  have h2 : (k₁ : ℤ) - (k₂ : ℤ) = 0 := by
    by_contra hne; apply hw; ext i
    have hi := congr_fun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hne
  exact_mod_cast sub_eq_zero.mp h2

/-- Section 8.2 density lemma (single ray): for a Borel nondegenerate regulated partition `P` of
$F(2^{\mathbb{Z}^n})$, any basepoint $a \in \mathbb{Z}^n$, nonzero direction $w \in \mathbb{Z}^n$,
and $u \in \mathsf{S}$, comeagre-many $x \in F(2^{\mathbb{Z}^n})$ fail to have the entire ray
$\{a + k w \mid k \in \mathbb{N}\}$ contained in $\partial_u \mathcal{P}_{[x]}$. -/
theorem mem_residual_no_boundary_ray {n : ℕ} {P : Set (Set (FreeSpace n))}
    (hP : IsBorelRegulatedPartition n P) (hnd : IsNondegenerateActionPartition n P)
    (a : Fin n → ℤ) {w : Fin n → ℤ} (hw : w ≠ 0) {u : Fin n → ℤ} (hu : u ∈ stdGen n) :
    {x : FreeSpace n | ∃ k : ℕ,
        a + (k : ℤ) • w ∉ intPartBoundaryDir u (orbitIntPartition n x P)} ∈
      residual (FreeSpace n) := by
  have hP' := isBorelRegulatedPartition_def n P ▸ hP
  have hact := isActionRegulatedPartition_def n P ▸ hP'.1
  obtain ⟨q, hq⟩ := exists_forces_partInteriorDir hP hnd hu
  have hres := mem_residual_exists_freeShift_of_forces_of_infinite hq (infinite_ray_intVec a hw)
  refine Filter.mem_of_superset hres fun x hx ↦ ?_
  rcases hx with ⟨g, ⟨k, rfl⟩, hgx⟩
  refine ⟨k, ?_⟩
  rw [mem_intPartBoundaryDir_orbitIntPartition_iff (isFreeAddAction_addFreePart n) hP'.1 x u,
    partBoundaryDir_eq_compl_partInteriorDir hact.1 hact.2.1 u, Set.mem_compl_iff, not_not,
    Descriptive.vadd_addFreePart_eq_freeShift]
  exact hgx

/-- Section 8.2 density lemma (uniform over all rays and directions): for a Borel nondegenerate
regulated partition `P` of $F(2^{\mathbb{Z}^n})$, comeagre-many $x \in F(2^{\mathbb{Z}^n})$ have
no infinite half-line $\{a + k w \mid k \in \mathbb{N}\}$ ($w \ne 0$) contained in
$\partial_u \mathcal{P}_{[x]}$ for any $u \in \mathsf{S}$. -/
theorem mem_residual_no_boundary_ray_all {n : ℕ} {P : Set (Set (FreeSpace n))}
    (hP : IsBorelRegulatedPartition n P) (hnd : IsNondegenerateActionPartition n P) :
    {x : FreeSpace n | ∀ (a : Fin n → ℤ) (w : Fin n → ℤ), w ≠ 0 →
        ∀ u ∈ stdGen n, ∃ k : ℕ,
          a + (k : ℤ) • w ∉ intPartBoundaryDir u (orbitIntPartition n x P)} ∈
      residual (FreeSpace n) := by
  have h2 : (⋂ (a : Fin n → ℤ) (w : {w : Fin n → ℤ // w ≠ 0})
      (u : {u : Fin n → ℤ // u ∈ stdGen n}),
      {x : FreeSpace n | ∃ k : ℕ,
        a + (k : ℤ) • w.1 ∉ intPartBoundaryDir u.1 (orbitIntPartition n x P)}) ∈
      residual (FreeSpace n) :=
    countable_iInter_mem.mpr fun a ↦ countable_iInter_mem.mpr fun w ↦
      countable_iInter_mem.mpr fun u ↦ mem_residual_no_boundary_ray hP hnd a w.2 u.2
  refine Filter.mem_of_superset h2 fun x hx a w hw u hu ↦ ?_
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx a) ⟨w, hw⟩) ⟨u, hu⟩

/-- Boundedness corollary for vertical virtual maximal surfaces (Section 8.2): if $x$ lies in the
no-ray comeager set, then for any $a \in \mathbb{Z}^n$, $d_1 \in \mathbb{Z}$, nonzero
$w \in \mathbb{Z}^n$, and $u \in \mathsf{S}$, there exists a largest $d_2 \ge d_1$ such that
$\{a + d \cdot w \mid d_1 < d \le d_2\} \subseteq \partial_u \mathcal{P}_{[x]}$. -/
theorem exists_greatest_boundary_segment_top {n : ℕ} {P : Set (Set (FreeSpace n))}
    {x : FreeSpace n}
    (hx : ∀ (a w : Fin n → ℤ), w ≠ 0 → ∀ u ∈ stdGen n, ∃ k : ℕ,
      a + (k : ℤ) • w ∉ intPartBoundaryDir u (orbitIntPartition n x P))
    (a : Fin n → ℤ) (d₁ : ℤ) {w : Fin n → ℤ} (hw : w ≠ 0) {u : Fin n → ℤ} (hu : u ∈ stdGen n) :
    ∃ d₂ : ℤ, d₁ ≤ d₂ ∧
      (∀ d : ℤ, d₁ < d → d ≤ d₂ →
        a + d • w ∈ intPartBoundaryDir u (orbitIntPartition n x P)) ∧
      a + (d₂ + 1) • w ∉ intPartBoundaryDir u (orbitIntPartition n x P) := by
  classical
  have hex := hx (a + (d₁ + 1) • w) w hw u hu
  let k₀ : ℕ := Nat.find hex
  refine ⟨d₁ + (k₀ : ℤ), by omega, fun d hd₁ hd₂ ↦ ?_, ?_⟩
  · have hmem := not_not.mp (Nat.find_min hex (show (d - (d₁ + 1)).toNat < k₀ by omega))
    have heq : a + d • w = (a + (d₁ + 1) • w) + ((d - (d₁ + 1)).toNat : ℤ) • w := by
      rw [add_assoc, ← add_smul]; congr 2; omega
    rwa [heq]
  · have hk₀_spec := Nat.find_spec hex
    have heq : a + (d₁ + (k₀ : ℤ) + 1) • w = (a + (d₁ + 1) • w) + (k₀ : ℤ) • w := by
      rw [add_assoc (a := a), ← add_smul]; congr 2; ring
    rwa [heq]

/-- Mutually orthogonal standard generator triples $\mathsf{T} \subseteq \mathsf{S}^3$. -/
def orthoGenTriples : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  (stdGen 3 ×ˢ stdGen 3 ×ˢ stdGen 3).filter fun t ↦
    t.2.1 ≠ t.1 ∧ t.2.1 ≠ -t.1 ∧
    t.2.2 ≠ t.1 ∧ t.2.2 ≠ -t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.2.2 ≠ -t.2.1

lemma orthoGenTriples_def :
    orthoGenTriples = (stdGen 3 ×ˢ stdGen 3 ×ˢ stdGen 3).filter fun t ↦
      t.2.1 ≠ t.1 ∧ t.2.1 ≠ -t.1 ∧
      t.2.2 ≠ t.1 ∧ t.2.2 ≠ -t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.2.2 ≠ -t.2.1 := by rfl

@[simp, grind =] lemma mem_orthoGenTriples_iff {u v w : Fin 3 → ℤ} :
    (u, v, w) ∈ orthoGenTriples ↔
      u ∈ stdGen 3 ∧ v ∈ stdGen 3 ∧ w ∈ stdGen 3 ∧
      v ≠ u ∧ v ≠ -u ∧ w ≠ u ∧ w ≠ -u ∧ w ≠ v ∧ w ≠ -v := by
  simp only [orthoGenTriples_def, Finset.mem_filter, Finset.mem_product]; tauto

private lemma infinite_zsmul_range {n : ℕ} {w : Fin n → ℤ} (hw : w ≠ 0) :
    (Set.range fun a : ℤ ↦ a • w).Infinite := by
  refine Set.infinite_range_of_injective fun a₁ a₂ h ↦ ?_
  have h1 : (a₁ - a₂) • w = 0 := by rw [sub_smul, sub_eq_zero]; exact h
  by_contra hne; apply hw; ext i
  have hi := congr_fun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hne)

/-- Generic cube amalgamation helper: given a finite index set `s`, conditions `q i` forcing
`A i`, and nonzero directions `dir i`, builds a centered cube condition `p₀` on
$[-R, R]^n \cap \mathbb{Z}^n$ (with $R \ge 1$ and $R \ge |a_i| + \mathrm{pad}$) forcing
`(a_i • dir i) +ᵥ x ∈ A i` for all `i ∈ s`. -/
private lemma exists_cube_amalgamation_along_lines {n : ℕ} {ι : Type*} (s : Finset ι)
    (q : ι → CohenCond n) (A : ι → Set (FreeSpace n)) (dir : ι → (Fin n → ℤ)) (pad : ℕ)
    (hq : ∀ i ∈ s, Forces (q i) (A i)) (hdir : ∀ i ∈ s, dir i ≠ 0) :
    ∃ (R : ℕ) (p₀ : CohenCond n) (a : ι → ℤ), 1 ≤ R ∧
      p₀.dom = (GenIntRect.ofLInfBall 0 R).toFinset ∧
      (∀ i ∈ s, (a i).natAbs + pad ≤ R) ∧
      Forces p₀ (⋂ i ∈ s, {x : FreeSpace n | (a i • dir i) +ᵥ x ∈ A i}) := by
  classical
  obtain ⟨g, hg_mem, _, hpair⟩ := CohenCond.exists_disjoint_translates_of_infinite s q
    (S := fun i ↦ Set.range fun a : ℤ ↦ a • dir i)
    (fun i hi ↦ infinite_zsmul_range (hdir i hi)) CohenCond.empty
  let r : CohenCond n := CohenCond.biUnion s (fun i ↦ (q i).translate (g i)) hpair
  let a : ι → ℤ := fun i ↦ if hi : i ∈ s then (hg_mem i hi).choose else 0
  have ha_spec : ∀ i ∈ s, a i • dir i = g i := fun i hi ↦ by
    simp only [a, dite_eq_left hi]; exact (hg_mem i hi).choose_spec
  let B : ℕ := max 1 (s.sup fun i ↦ (a i).natAbs + pad)
  obtain ⟨R, hBR, _, _, p₀, hp₀r, hp₀dom⟩ := r.exists_cube_extension_ge_and_dvd B Nat.one_pos
  refine ⟨R, p₀, a, (le_max_left 1 _).trans hBR, hp₀dom, fun i hi ↦
    ((Finset.le_sup (f := fun i ↦ (a i).natAbs + pad) hi).trans (le_max_right 1 _)).trans hBR, ?_⟩
  rw [forces_finset_biInter]; intro i hi
  have h1 : Forces p₀ (Descriptive.freeShift (g i) ⁻¹' A i) :=
    ((hq i hi).translate (g i)).mono_cond (hp₀r.trans (CohenCond.extends_biUnion hpair hi))
  refine h1.mono_set fun x hx ↦ ?_
  change (a i • dir i) +ᵥ x ∈ A i
  rw [Descriptive.vadd_addFreePart_eq_freeShift, ha_spec i hi]; exact hx

/-- Condition $p_0$ satisfying $(\filledstar)$ in dimension $3$ (Section 8.2): for any Borel
nondegenerate regulated partition `P` of $F(2^{\mathbb{Z}^3})$, there exist $s \ge 1$ and a Cohen
condition `p₀` with domain $[-s, s]^3 \cap \mathbb{Z}^3$ forcing that for every orthogonal
generator triple $(u, v, w) \in \mathsf{T}$, there exists $a \in [-s, s] \cap \mathbb{Z}$ with
$(a \cdot w) +ᵥ x \in \partial_{u \setminus v} \mathcal{P}$. -/
theorem exists_cond_filledStar_dim3 {P : Set (Set (FreeSpace 3))}
    (hP : IsBorelRegulatedPartition 3 P) (hnd : IsNondegenerateActionPartition 3 P) :
    ∃ (s : ℕ) (p₀ : CohenCond 3), 1 ≤ s ∧
      p₀.dom = (GenIntRect.ofLInfBall 0 s).toFinset ∧
      Forces p₀ {x : FreeSpace 3 |
        ∀ u ∈ stdGen 3, ∀ v ∈ stdGen 3, v ≠ u → v ≠ -u →
        ∀ w ∈ stdGen 3, w ≠ u → w ≠ -u → w ≠ v → w ≠ -v →
          ∃ a : ℤ, -(s : ℤ) ≤ a ∧ a ≤ (s : ℤ) ∧
            (a • w) +ᵥ x ∈ partBoundaryDirDiff u v P} := by
  classical
  have hq_ex : ∀ t : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ),
      t ∈ orthoGenTriples → ∃ q : CohenCond 3, Forces q (partBoundaryDirDiff t.1 t.2.1 P) := by
    rintro ⟨u, v, w⟩ ht
    rcases mem_orthoGenTriples_iff.mp ht with ⟨hu, hv, _, hvu, hvnu, _, _, _, _⟩
    exact exists_forces_partBoundaryDirDiff hP hnd hu hv hvu.symm
      (fun h : u = -v ↦ hvnu (by rw [h, neg_neg]))
  let q : ((Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ)) → CohenCond 3 :=
    fun t ↦ if ht : t ∈ orthoGenTriples then (hq_ex t ht).choose else CohenCond.empty
  obtain ⟨s, p₀, a, hs1, hp₀dom, habound, hforces⟩ := exists_cube_amalgamation_along_lines
    orthoGenTriples q (fun t ↦ partBoundaryDirDiff t.1 t.2.1 P) (fun t ↦ t.2.2) 0
    (fun t ht ↦ by simp only [q, dite_eq_left ht]; exact (hq_ex t ht).choose_spec)
    (fun ⟨_, _, _⟩ ht ↦ stdGen_ne_zero (mem_orthoGenTriples_iff.mp ht).2.2.1)
  refine ⟨s, p₀, hs1, hp₀dom, hforces.mono_set fun x hx u hu v hv hvu hvnu w hw hwu hwnu hwv
    hwnv ↦ ?_⟩
  have ht : (u, v, w) ∈ orthoGenTriples :=
    mem_orthoGenTriples_iff.mpr ⟨hu, hv, hw, hvu, hvnu, hwu, hwnu, hwv, hwnv⟩
  have habs := habound (u, v, w) ht
  exact ⟨a (u, v, w), by omega, by omega, Set.mem_iInter₂.mp hx (u, v, w) ht⟩

/-- Distinct pairs of coordinate directions $(i, j) \in (\mathrm{Fin}\,n)^2$ with $i \ne j$. -/
def distinctCoordPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2

lemma distinctCoordPairs_def (n : ℕ) :
    distinctCoordPairs n = (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2 := by rfl

@[simp, grind =] lemma mem_distinctCoordPairs_iff {n : ℕ} {i j : Fin n} :
    (i, j) ∈ distinctCoordPairs n ↔ i ≠ j := by simp [distinctCoordPairs_def]

/-- Initial condition $p_0$ in general dimension $n$ (Section 9): for any Borel nondegenerate
regulated partition `P` of $F(2^{\mathbb{Z}^n})$, there exist $d_0 \ge 1$ and a Cohen condition
`p₀` with domain $[-d_0, d_0]^n \cap \mathbb{Z}^n$ forcing that for all distinct
$i, j : \mathrm{Fin}\,n$, there exists $a \in \mathbb{Z}$ such that both $a e_j$ and
$a e_j + e_i$ lie in `p₀.dom` and $(a e_j) +ᵥ x$, $(a e_j + e_i) +ᵥ x$ belong to the same piece
of `P`. -/
theorem exists_cond_initial_dimN {n : ℕ} {P : Set (Set (FreeSpace n))}
    (hP : IsBorelRegulatedPartition n P) (hnd : IsNondegenerateActionPartition n P) :
    ∃ (d₀ : ℕ) (p₀ : CohenCond n), 1 ≤ d₀ ∧
      p₀.dom = (GenIntRect.ofLInfBall 0 d₀).toFinset ∧
      Forces p₀ {x : FreeSpace n |
        ∀ i j : Fin n, i ≠ j →
          ∃ a : ℤ,
            a • stdBasisVec n j ∈ p₀.dom ∧
            a • stdBasisVec n j + stdBasisVec n i ∈ p₀.dom ∧
            ∃ A ∈ P, (a • stdBasisVec n j) +ᵥ x ∈ A ∧
              (a • stdBasisVec n j + stdBasisVec n i) +ᵥ x ∈ A} := by
  classical
  have hq_ex : ∀ ij : Fin n × Fin n,
      ∃ q : CohenCond n, Forces q (partInteriorDir (stdBasisVec n ij.1) P) :=
    fun ij ↦ exists_forces_partInteriorDir hP hnd (stdBasisVec_mem_stdGen ij.1)
  obtain ⟨d₀, p₀, a, hd₀1, hp₀dom, habound, hforces⟩ := exists_cube_amalgamation_along_lines
    (distinctCoordPairs n) (fun ij ↦ (hq_ex ij).choose)
    (fun ij ↦ partInteriorDir (stdBasisVec n ij.1) P) (fun ij ↦ stdBasisVec n ij.2) 1
    (fun ij _ ↦ (hq_ex ij).choose_spec) (fun ij _ ↦ Combinatorics.Grid.stdBasisVec_ne_zero ij.2)
  refine ⟨d₀, p₀, hd₀1, hp₀dom, hforces.mono_set fun x hx i j hij ↦ ?_⟩
  have hij_mem : (i, j) ∈ distinctCoordPairs n := mem_distinctCoordPairs_iff.mpr hij
  have ha_bound := habound (i, j) hij_mem
  have hmem1 : a (i, j) • stdBasisVec n j ∈ p₀.dom := by
    rw [hp₀dom, GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.intLInfNorm_le_iff]
    intro k; simp only [Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_apply]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, mul_one]; omega
    · simp only [hkj, ↓reduceIte, mul_zero]; simp
  have hmem2 : a (i, j) • stdBasisVec n j + stdBasisVec n i ∈ p₀.dom := by
    rw [hp₀dom, GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.intLInfNorm_le_iff]
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Combinatorics.Grid.stdBasisVec_apply]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, mul_one, hij.symm, add_zero]; omega
    · by_cases hki : k = i
      · subst hki; simp only [hkj, ↓reduceIte, mul_zero, zero_add]; omega
      · simp only [hkj, hki, ↓reduceIte, mul_zero, add_zero]; simp
  rcases mem_partInteriorDir_iff.mp (Set.mem_iInter₂.mp hx (i, j) hij_mem) with
    ⟨A, hAP, haxA, heiaxA⟩
  exact ⟨a (i, j), hmem1, hmem2, A, hAP, haxA, by rwa [add_comm, add_vadd]⟩

end GenericOrbitForcing

/-! ### 4. Smooth Discrete-Action Lift (Erratum 2 Counterexample) -/

section SmoothCounterexample

/-- Lifts a rectangular partition `Q` of $\mathbb{Z}^n$ to a set partition of the translation
$\mathbb{Z}^n$-action on $\mathbb{Z}^n$. -/
def smoothLiftPartition {n : ℕ} (Q : Set (GenIntRect n)) : Set (Set (Fin n → ℤ)) :=
  GenIntRect.toSet '' Q

lemma smoothLiftPartition_def {n : ℕ} (Q : Set (GenIntRect n)) :
    smoothLiftPartition Q = GenIntRect.toSet '' Q := by rfl

@[simp, grind =] lemma mem_smoothLiftPartition_iff {n : ℕ} {Q : Set (GenIntRect n)}
    {A : Set (Fin n → ℤ)} :
    A ∈ smoothLiftPartition Q ↔ ∃ R ∈ Q, R.toSet = A := by rfl

/-- The translation action of $\mathbb{Z}^n$ on itself is free. -/
theorem isFreeAddAction_intVec (n : ℕ) : IsFreeAddAction n (Fin n → ℤ) := by
  rw [isFreeAddAction_def]; intro g x h; simpa [vadd_eq_add] using h

/-- The translation action of $\mathbb{Z}^n$ on itself (discrete topology) is continuous. -/
theorem isContinuousAddAction_intVec (n : ℕ) : IsContinuousAddAction n (Fin n → ℤ) := by
  rw [isContinuousAddAction_def]; exact fun _ ↦ continuous_of_discreteTopology

/-- The translation action of $\mathbb{Z}^n$ on itself (Borel $\sigma$-algebra) is Borel. -/
theorem isBorelAddAction_intVec (n : ℕ) : IsBorelAddAction n (Fin n → ℤ) := by
  rw [isBorelAddAction_def]
  have hc := isContinuousAddAction_def n (Fin n → ℤ) ▸ isContinuousAddAction_intVec n
  exact fun g ↦ (hc g).measurable

/-- If `Q` is a rectangular partition of $\mathbb{Z}^n$, then `smoothLiftPartition Q` is a
regulated partition of the translation $\mathbb{Z}^n$-action on $\mathbb{Z}^n$. -/
theorem isActionRegulatedPartition_smoothLift {n : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsIntRectPartition Q) :
    IsActionRegulatedPartition n (smoothLiftPartition Q) := by
  have hQ' := isIntRectPartition_def Q ▸ hQ
  rw [isActionRegulatedPartition_def]
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · obtain ⟨R, hRQ, hxR⟩ := hQ'.1 x; exact ⟨R.toSet, ⟨R, hRQ, rfl⟩, hxR⟩
  · rintro _ ⟨R₁, hR₁, rfl⟩ _ ⟨R₂, hR₂, rfl⟩ hne
    exact hQ'.2 hR₁ hR₂ fun h ↦ hne (congr_arg GenIntRect.toSet h)
  · rintro _ ⟨R, -, rfl⟩; exact ⟨0, R, by ext y; simp [vadd_eq_add]⟩

/-- Every rectangular partition of $\mathbb{Z}^n$ lifts to a clopen regulated partition on the
discrete space $\mathbb{Z}^n$. -/
theorem isClopenRegulatedPartition_smoothLift {n : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsIntRectPartition Q) :
    IsClopenRegulatedPartition n (smoothLiftPartition Q) := by
  rw [isClopenRegulatedPartition_def]
  exact ⟨isActionRegulatedPartition_smoothLift hQ, fun _ ↦ isClopen_discrete _⟩

/-- Every rectangular partition of $\mathbb{Z}^n$ lifts to a Borel regulated partition on the
discrete space $\mathbb{Z}^n$. -/
theorem isBorelRegulatedPartition_smoothLift {n : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsIntRectPartition Q) :
    IsBorelRegulatedPartition n (smoothLiftPartition Q) :=
  (isClopenRegulatedPartition_smoothLift hQ).isBorel

/-- A rectangular partition `Q` of $\mathbb{Z}^n$ is nondegenerate if in every coordinate direction
$e_i$, some rectangle $R \in Q$ has strictly positive span $R.\mathrm{lower}_i <
R.\mathrm{upper}_i$. -/
def IsNondegenerateIntPartition {n : ℕ} (Q : Set (GenIntRect n)) : Prop :=
  ∀ i : Fin n, ∃ R ∈ Q, R.lower i < R.upper i

lemma isNondegenerateIntPartition_def {n : ℕ} (Q : Set (GenIntRect n)) :
    IsNondegenerateIntPartition Q = ∀ i : Fin n, ∃ R ∈ Q, R.lower i < R.upper i := by rfl

/-- If `Q` is a nondegenerate rectangular partition of $\mathbb{Z}^n$, then
`smoothLiftPartition Q` is nondegenerate as an action partition on $\mathbb{Z}^n$. -/
theorem isNondegenerate_smoothLift {n : ℕ} {Q : Set (GenIntRect n)}
    (hnd : IsNondegenerateIntPartition Q) :
    IsNondegenerateActionPartition n (smoothLiftPartition Q) := by
  rw [isNondegenerateActionPartition_def]; intro x i
  obtain ⟨R, hRQ, hlt⟩ := hnd i
  refine ⟨R.lower - x, R.toSet, ⟨R, hRQ, rfl⟩,
    by simpa [vadd_eq_add] using R.lower_mem_toSet, ?_⟩
  rw [vadd_eq_add, add_assoc, sub_add_cancel]; intro j
  simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_apply]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]; omega
  · simp only [hji, ↓reduceIte, zero_add]; exact ⟨le_rfl, R.le j⟩

private lemma orbitIntPartition_smoothLift {n : ℕ} (Q : Set (GenIntRect n)) (x : Fin n → ℤ) :
    orbitIntPartition n x (smoothLiftPartition Q) =
      (fun R : GenIntRect n ↦
        ⟨fun i ↦ R.lower i - x i, fun i ↦ R.upper i - x i,
          fun i ↦ by have := R.le i; omega⟩) '' Q := by
  ext S; simp only [mem_orbitIntPartition_iff, mem_smoothLiftPartition_iff, Set.mem_image]
  constructor
  · rintro ⟨R, hRQ, hReq⟩; refine ⟨R, hRQ, ?_⟩
    have hset : S.toSet = (fun g : Fin n → ℤ ↦ g - x) '' R.toSet := by
      ext g
      have hmem : g + x ∈ R.toSet ↔ g ∈ S.toSet := by
        rw [hReq]; simp only [Set.mem_image, vadd_eq_add]
        exact ⟨fun ⟨k, hk, hkx⟩ ↦ (add_right_cancel hkx) ▸ hk, fun hg ↦ ⟨g, hg, rfl⟩⟩
      simp only [Set.mem_image]
      exact ⟨fun hg ↦ ⟨g + x, hmem.mpr hg, add_sub_cancel_right g x⟩,
        fun ⟨k, hk, hkx⟩ ↦ hmem.mp (by rw [← hkx, sub_add_cancel]; exact hk)⟩
    ext i
    · rcases (hset ▸ S.lower_mem_toSet) with ⟨k, hkR, hkx⟩
      have h2 : R.lower - x ∈ S.toSet := hset.symm ▸ ⟨R.lower, R.lower_mem_toSet, rfl⟩
      have h3 := congr_fun hkx i; simp only [Pi.sub_apply] at h3
      have h4 := (hkR i).1; have h5 := (h2 i).1; simp only [Pi.sub_apply] at h5
      dsimp only; omega
    · rcases (hset ▸ S.upper_mem_toSet) with ⟨k, hkR, hkx⟩
      have h2 : R.upper - x ∈ S.toSet := hset.symm ▸ ⟨R.upper, R.upper_mem_toSet, rfl⟩
      have h3 := congr_fun hkx i; simp only [Pi.sub_apply] at h3
      have h4 := (hkR i).2; have h5 := (h2 i).2; simp only [Pi.sub_apply] at h5
      dsimp only; omega
  · rintro ⟨R, hRQ, rfl⟩; refine ⟨R, hRQ, ?_⟩
    ext y; simp only [Set.mem_image, vadd_eq_add, GenIntRect.mem_toSet]
    exact ⟨fun hy ↦ ⟨y - x, fun i ↦ by have := hy i; simp only [Pi.sub_apply]; omega,
      sub_add_cancel y x⟩, fun ⟨g, hg, hgy⟩ i ↦ by
        rw [← hgy]; have := hg i; simp only [Pi.add_apply]; omega⟩

/-- Translating a rectangular partition `Q` of $\mathbb{Z}^n$ preserves $\gamma$-regulation. -/
theorem isGammaRegulatedInt_translate {n γ : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsGammaRegulatedInt γ Q) (x : Fin n → ℤ) :
    IsGammaRegulatedInt γ (orbitIntPartition n x (smoothLiftPartition Q)) := by
  have hQ' := isGammaRegulatedInt_def γ Q ▸ hQ
  have hQgam := isGammaRegulated_def γ (inducedRealPartition Q) ▸ hQ'.2
  have hQreg := isRegulatedPartition_def (inducedRealPartition Q) ▸ hQgam.1
  have hQcov := isRegulatedCover_def (inducedRealPartition Q) ▸ hQreg.1
  have hpart : IsIntRectPartition (orbitIntPartition n x (smoothLiftPartition Q)) :=
    isIntRectPartition_orbitIntPartition (isFreeAddAction_intVec n)
      (isActionRegulatedPartition_smoothLift hQ'.1) x
  rw [isGammaRegulatedInt_def, isGammaRegulated_def]
  refine ⟨hpart, isRegulatedPartition_inducedRealPartition hpart, fun y ↦ ?_⟩
  let y' : Fin n → ℝ := fun i ↦ y i + (x i : ℝ)
  let tr : GenIntRect n → GenIntRect n := fun R ↦
    ⟨fun i ↦ R.lower i - x i, fun i ↦ R.upper i - x i, fun i ↦ by have := R.le i; omega⟩
  have htr_box : ∀ R : GenIntRect n,
      y ∈ Box.Icc (intRectCube (tr R)) ↔ y' ∈ Box.Icc (intRectCube R) := fun R ↦ by
    simp only [mem_boxIcc_iff, intRectCube_lower, intRectCube_upper, tr, y']
    refine forall_congr' fun i ↦ ?_; push_cast
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let f : Box (Fin n) → Box (Fin n) := fun B ↦
    ⟨fun i ↦ B.lower i + (x i : ℝ), fun i ↦ B.upper i + (x i : ℝ),
      fun i ↦ by have := B.lower_lt_upper i; linarith⟩
  have hf_inj : Function.Injective f := fun B₁ B₂ h ↦ by
    have hlo : B₁.lower = B₂.lower := funext fun i ↦ by
      have := congr_fun (congr_arg Box.lower h) i; dsimp [f] at this; linarith
    have hup : B₁.upper = B₂.upper := funext fun i ↦ by
      have := congr_fun (congr_arg Box.upper h) i; dsimp [f] at this; linarith
    exact Box.ext_iff.mpr fun z ↦ by simp only [Box.mem_def, hlo, hup]
  have hf_maps : Set.MapsTo f
      (containingBoxes (inducedRealPartition (orbitIntPartition n x (smoothLiftPartition Q))) y)
      (containingBoxes (inducedRealPartition Q) y') := by
    intro B hB
    rw [mem_containingBoxes_iff, inducedRealPartition_def] at hB ⊢
    rcases hB with ⟨⟨S, hS, rfl⟩, hyS⟩
    rw [orbitIntPartition_smoothLift] at hS
    rcases hS with ⟨R, hRQ, rfl⟩
    have hfR : f (intRectCube (tr R)) = intRectCube R := by
      have hlo : (f (intRectCube (tr R))).lower = (intRectCube R).lower := by
        funext i; simp only [f, intRectCube_lower, tr]; push_cast; ring
      have hup : (f (intRectCube (tr R))).upper = (intRectCube R).upper := by
        funext i; simp only [f, intRectCube_upper, tr]; push_cast; ring
      exact Box.ext_iff.mpr fun z ↦ by simp only [Box.mem_def, hlo, hup]
    rw [hfR]; exact ⟨⟨R, hRQ, rfl⟩, (htr_box R).mp hyS⟩
  have hfin : (containingBoxes (inducedRealPartition Q) y').Finite :=
    let ⟨_, hd⟩ := hQcov.1
    (finite_and_ncard_le_two_pow_containingBoxes hd hQreg.2 y').1
  calc partitionNum (inducedRealPartition (orbitIntPartition n x (smoothLiftPartition Q))) y
      = (containingBoxes
          (inducedRealPartition (orbitIntPartition n x (smoothLiftPartition Q))) y).ncard :=
        partitionNum_def _ _
    _ = (f '' containingBoxes
          (inducedRealPartition (orbitIntPartition n x (smoothLiftPartition Q))) y).ncard :=
        (Set.ncard_image_of_injective _ hf_inj).symm
    _ ≤ (containingBoxes (inducedRealPartition Q) y').ncard :=
        Set.ncard_le_ncard (Set.image_subset_iff.mpr hf_maps) hfin
    _ = partitionNum (inducedRealPartition Q) y' := (partitionNum_def _ _).symm
    _ ≤ γ := hQgam.2 y'

/-- If `Q` is a $\gamma$-regulated partition of $\mathbb{Z}^n$, then `smoothLiftPartition Q` is a
$\gamma$-regulated action partition of $\mathbb{Z}^n$. -/
theorem isGammaRegulatedAction_smoothLift {n γ : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsGammaRegulatedInt γ Q) :
    IsGammaRegulatedAction n γ (smoothLiftPartition Q) := by
  have hQ' := isGammaRegulatedInt_def γ Q ▸ hQ
  rw [isGammaRegulatedAction_def]
  exact ⟨isActionRegulatedPartition_smoothLift hQ'.1, fun x ↦ isGammaRegulatedInt_translate hQ x⟩

/-- If `Q` is a minimal regulated partition of $\mathbb{Z}^n$, then `smoothLiftPartition Q` is a
minimal regulated action partition of $\mathbb{Z}^n$. -/
theorem isMinimalActionPartition_smoothLift {n : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsMinimalRegulatedInt Q) :
    IsMinimalActionPartition n (smoothLiftPartition Q) := by
  rw [isMinimalActionPartition_def]; rw [isMinimalRegulatedInt_def] at hQ
  exact isGammaRegulatedAction_smoothLift hQ

/-- Counterexample lift for Erratum 2 (Theorem `thm:main1` Part 2 and Theorem `thm:hrp`):
the discrete space $X = \mathbb{Z}^n$ (`Fin n → ℤ`) is a $0$-dimensional Polish space with a free
continuous (hence Borel) $\mathbb{Z}^n$-action, and any nondegenerate minimal regulated partition
`Q` of $\mathbb{Z}^n$ lifts to a clopen (hence Borel) nondegenerate minimal regulated partition of
$X$. -/
theorem exists_smooth_borel_minimal_regulated_of_int {n : ℕ} {Q : Set (GenIntRect n)}
    (hmin : IsMinimalRegulatedInt Q) (hnd : IsNondegenerateIntPartition Q) :
    PolishSpace (Fin n → ℤ) ∧
    ZeroDimensionalSpace (Fin n → ℤ) ∧
    IsFreeAddAction n (Fin n → ℤ) ∧
    IsContinuousAddAction n (Fin n → ℤ) ∧
    IsBorelAddAction n (Fin n → ℤ) ∧
    ∃ P : Set (Set (Fin n → ℤ)),
      IsClopenRegulatedPartition n P ∧
      IsBorelRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      IsMinimalActionPartition n P := by
  have hpart : IsIntRectPartition Q := (isGammaRegulatedInt_def (n + 1) Q ▸
    (isMinimalRegulatedInt_def Q ▸ hmin)).1
  exact ⟨inferInstance, inferInstance, isFreeAddAction_intVec n, isContinuousAddAction_intVec n,
    isBorelAddAction_intVec n, smoothLiftPartition Q,
    isClopenRegulatedPartition_smoothLift hpart,
    isBorelRegulatedPartition_smoothLift hpart,
    isNondegenerate_smoothLift hnd,
    isMinimalActionPartition_smoothLift hmin⟩

end SmoothCounterexample

end Papers.arxiv_2603_04693
