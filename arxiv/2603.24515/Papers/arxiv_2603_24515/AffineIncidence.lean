module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Eion Mulrenin, Cosmin
   Pohoata, "Two counterexamples to a conjecture about even cycles", arXiv:2603.24515 (v1),
   https://arxiv.org/abs/2603.24515v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Combinatorics.Domination.Product

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.FieldTheory.Finiteness

/-!
# Finite-Field Affine Incidence Geometry and Planar Intersection Decomposition

This module formalizes the affine incidence geometry and planar decomposition of the
line-intersection graph from Conlon, Mulrenin, and Pohoata (*Two counterexamples to a conjecture
about even cycles*, arXiv:2603.24515v1) under standard Lean axioms directly on Mathlib's
`AffineSubspace F (Fin k → F)` and `SimpleGraph` carriers:

1. **Affine lines, affine $2$-planes, and parallel line classes in `Fin k → F`**:
   `IsAffineLine`, `IsAffinePlane`, `parallelClassOfDir`, and `IsParallelLineClass`, together with
   equivalence to `AffineSubspace.Parallel`, unique point-cover, disjointness, quotient bijection
   `parallelClassOfDirEquivQuotient`, and finite-field cardinalities `Nat.card K = q ^ (k - 1)`.
2. **Point–line bipartite incidence graph $G_{\mathscr{L}}(F)$**:
   `pointLineIncidenceGraph`, bipartiteness, decidability, line count `m * q ^ (k - 1)`, uniform
   point degree `m`, and edge count `m * q ^ k` (`q ^ 6` for `m = q` and `k = 5`).
3. **Planar decomposition of the line-intersection graph**:
   `lineIntersectionGraph`, `commonPlanes`, `linesInPlane`, uniqueness of coplanar spans and skew
   disjointness across distinct common $2$-planes, unique intersection points inside each common
   plane, finite-field counts `q ^ (k - 2)` and `q`, and the explicit graph isomorphism
   `lineIntersectionGraphIsoSigma` (plus `lineIntersectionGraphIsoFinFive` for `k = 5`).

## Main declarations

- `Papers.arxiv_2603_24515.IsAffineLine`, `Papers.arxiv_2603_24515.IsAffinePlane`,
  `Papers.arxiv_2603_24515.parallelClassOfDir`, `Papers.arxiv_2603_24515.IsParallelLineClass`,
  `Papers.arxiv_2603_24515.isParallelLineClass_iff_exists_parallel`,
  `Papers.arxiv_2603_24515.parallelClassOfDirEquivQuotient`,
  `Papers.arxiv_2603_24515.IsParallelLineClass.natCard_eq`
- `Papers.arxiv_2603_24515.pointLineIncidenceGraph`,
  `Papers.arxiv_2603_24515.card_edgeFinset_pointLineIncidenceGraph_iUnion`
- `Papers.arxiv_2603_24515.lineIntersectionGraph`, `Papers.arxiv_2603_24515.commonPlanes`,
  `Papers.arxiv_2603_24515.linesInPlane`,
  `Papers.arxiv_2603_24515.lineIntersectionGraphIsoSigma`,
  `Papers.arxiv_2603_24515.lineIntersectionGraphIsoFinFive`

## Source correspondence

All labels below refer to `cycles.tex`:
- Section 3 setup and `\label{thm: main}`: `IsAffineLine`, `IsAffinePlane`, `parallelClassOfDir`,
  `IsParallelLineClass`, `pointLineIncidenceGraph`,
  `card_edgeFinset_pointLineIncidenceGraph_iUnion`.
- `\label{lem: intersection-graph}`: `lineIntersectionGraph`, `commonPlanes`, `linesInPlane`,
  `natCard_commonPlanes`, `natCard_linesInPlane_left`, `natCard_linesInPlane_right`,
  `lineIntersectionGraphIsoSigma`, `lineIntersectionGraphIsoFinFive`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Affine

namespace Papers.arxiv_2603_24515

/-! ### 1. Affine Lines, Affine 2-Planes, and Parallel Line Classes in `Fin k → F` -/

section AffineLinesAndParallelClasses

/-- An affine subspace `L` of `Fin k → F` is an **affine line** if it is nonempty and its direction
submodule has dimension `1` over `F`. -/
def IsAffineLine {F : Type*} [Field F] {k : ℕ} (L : AffineSubspace F (Fin k → F)) : Prop :=
  (L : Set (Fin k → F)).Nonempty ∧ Module.finrank F L.direction = 1

lemma isAffineLine_def {F : Type*} [Field F] {k : ℕ} (L : AffineSubspace F (Fin k → F)) :
    IsAffineLine L ↔ (L : Set (Fin k → F)).Nonempty ∧ Module.finrank F L.direction = 1 := Iff.rfl

@[simp, grind =]
lemma isAffineLine_iff {F : Type*} [Field F] {k : ℕ} {L : AffineSubspace F (Fin k → F)} :
    IsAffineLine L ↔ (L : Set (Fin k → F)).Nonempty ∧ Module.finrank F L.direction = 1 := Iff.rfl

/-- An affine subspace `P` of `Fin k → F` is an **affine 2-plane** if it is nonempty and its
direction submodule has dimension `2` over `F`. -/
def IsAffinePlane {F : Type*} [Field F] {k : ℕ} (P : AffineSubspace F (Fin k → F)) : Prop :=
  (P : Set (Fin k → F)).Nonempty ∧ Module.finrank F P.direction = 2

lemma isAffinePlane_def {F : Type*} [Field F] {k : ℕ} (P : AffineSubspace F (Fin k → F)) :
    IsAffinePlane P ↔ (P : Set (Fin k → F)).Nonempty ∧ Module.finrank F P.direction = 2 := Iff.rfl

@[simp, grind =]
lemma isAffinePlane_iff {F : Type*} [Field F] {k : ℕ} {P : AffineSubspace F (Fin k → F)} :
    IsAffinePlane P ↔ (P : Set (Fin k → F)).Nonempty ∧ Module.finrank F P.direction = 2 := Iff.rfl

/-- The **parallel class** of nonempty affine subspaces of `Fin k → F` having direction `D`. -/
def parallelClassOfDir {F : Type*} [Field F] {k : ℕ} (D : Submodule F (Fin k → F)) :
    Set (AffineSubspace F (Fin k → F)) :=
  {L : AffineSubspace F (Fin k → F) | (L : Set (Fin k → F)).Nonempty ∧ L.direction = D}

lemma parallelClassOfDir_def {F : Type*} [Field F] {k : ℕ} (D : Submodule F (Fin k → F)) :
    parallelClassOfDir D =
      {L : AffineSubspace F (Fin k → F) | (L : Set (Fin k → F)).Nonempty ∧ L.direction = D} := rfl

@[simp, grind =]
lemma mem_parallelClassOfDir {F : Type*} [Field F] {k : ℕ} {D : Submodule F (Fin k → F)}
    {L : AffineSubspace F (Fin k → F)} :
    L ∈ parallelClassOfDir D ↔ (L : Set (Fin k → F)).Nonempty ∧ L.direction = D := Iff.rfl

/-- A set `K` of affine subspaces of `Fin k → F` is a **parallel line class** if
`K = parallelClassOfDir D` for some `1`-dimensional submodule `D` of `Fin k → F`. -/
def IsParallelLineClass {F : Type*} [Field F] {k : ℕ}
    (K : Set (AffineSubspace F (Fin k → F))) : Prop :=
  ∃ D : Submodule F (Fin k → F), Module.finrank F D = 1 ∧ K = parallelClassOfDir D

lemma isParallelLineClass_def {F : Type*} [Field F] {k : ℕ}
    (K : Set (AffineSubspace F (Fin k → F))) :
    IsParallelLineClass K ↔
      ∃ D : Submodule F (Fin k → F), Module.finrank F D = 1 ∧ K = parallelClassOfDir D := Iff.rfl

@[simp, grind =]
lemma isParallelLineClass_iff {F : Type*} [Field F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} :
    IsParallelLineClass K ↔
      ∃ D : Submodule F (Fin k → F), Module.finrank F D = 1 ∧ K = parallelClassOfDir D := Iff.rfl

/-- Every affine subspace `AffineSubspace.mk' x D` belongs to `parallelClassOfDir D`. -/
lemma mk'_mem_parallelClassOfDir {F : Type*} [Field F] {k : ℕ} (x : Fin k → F)
    (D : Submodule F (Fin k → F)) :
    AffineSubspace.mk' x D ∈ parallelClassOfDir D :=
  ⟨AffineSubspace.mk'_nonempty x D, AffineSubspace.direction_mk' x D⟩

/-- Every parallel class `parallelClassOfDir D` is nonempty. -/
lemma parallelClassOfDir_nonempty {F : Type*} [Field F] {k : ℕ} (D : Submodule F (Fin k → F)) :
    (parallelClassOfDir D).Nonempty := ⟨AffineSubspace.mk' 0 D, mk'_mem_parallelClassOfDir 0 D⟩

/-- Every parallel line class is nonempty. -/
lemma IsParallelLineClass.nonempty {F : Type*} [Field F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} (hK : IsParallelLineClass K) : K.Nonempty := by
  rcases hK with ⟨D, _, rfl⟩; exact parallelClassOfDir_nonempty D

/-- Every element of a parallel line class is an affine line. -/
lemma IsParallelLineClass.isAffineLine_of_mem {F : Type*} [Field F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} (hK : IsParallelLineClass K)
    {L : AffineSubspace F (Fin k → F)} (hL : L ∈ K) : IsAffineLine L := by
  rcases hK with ⟨D, hD, rfl⟩; exact ⟨hL.1, hL.2 ▸ hD⟩

/-- Two parallel classes `parallelClassOfDir D₁` and `parallelClassOfDir D₂` are equal iff
`D₁ = D₂`. -/
@[simp, grind =]
theorem parallelClassOfDir_inj {F : Type*} [Field F] {k : ℕ}
    {D₁ D₂ : Submodule F (Fin k → F)} :
    parallelClassOfDir D₁ = parallelClassOfDir D₂ ↔ D₁ = D₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : AffineSubspace.mk' 0 D₁ ∈ parallelClassOfDir D₂ :=
    h ▸ mk'_mem_parallelClassOfDir 0 D₁
  simpa [AffineSubspace.direction_mk'] using hmem.2

/-- Distinct direction submodules give disjoint parallel classes. -/
theorem disjoint_parallelClassOfDir {F : Type*} [Field F] {k : ℕ}
    {D₁ D₂ : Submodule F (Fin k → F)} (hne : D₁ ≠ D₂) :
    Disjoint (parallelClassOfDir D₁) (parallelClassOfDir D₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

/-- Distinct parallel line classes are disjoint as sets of affine subspaces. -/
theorem IsParallelLineClass.disjoint_of_ne {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) : Disjoint K₁ K₂ := by
  rcases hK₁ with ⟨D₁, _, rfl⟩; rcases hK₂ with ⟨D₂, _, rfl⟩
  exact disjoint_parallelClassOfDir fun hD ↦ hne (hD ▸ rfl)

/-- Every point `x : Fin k → F` lies in a unique affine subspace in `parallelClassOfDir D`. -/
theorem existsUnique_mem_parallelClassOfDir {F : Type*} [Field F] {k : ℕ}
    (D : Submodule F (Fin k → F)) (x : Fin k → F) :
    ∃! L : AffineSubspace F (Fin k → F), L ∈ parallelClassOfDir D ∧ x ∈ L :=
  ⟨AffineSubspace.mk' x D,
    ⟨mk'_mem_parallelClassOfDir x D, AffineSubspace.self_mem_mk' x D⟩,
    fun _ ⟨⟨_, hdir⟩, hx⟩ ↦ hdir ▸ (AffineSubspace.mk'_eq hx).symm⟩

/-- Every point `x : Fin k → F` lies in a unique line of a parallel line class `K`. -/
theorem IsParallelLineClass.existsUnique_line_mem {F : Type*} [Field F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} (hK : IsParallelLineClass K) (x : Fin k → F) :
    ∃! L : AffineSubspace F (Fin k → F), L ∈ K ∧ x ∈ L := by
  rcases hK with ⟨D, _, rfl⟩; exact existsUnique_mem_parallelClassOfDir D x

/-- Two affine subspaces in `parallelClassOfDir D` sharing a point are equal. -/
theorem eq_of_mem_parallelClassOfDir_of_mem {F : Type*} [Field F] {k : ℕ}
    {D : Submodule F (Fin k → F)} {L₁ L₂ : AffineSubspace F (Fin k → F)}
    (h₁ : L₁ ∈ parallelClassOfDir D) (h₂ : L₂ ∈ parallelClassOfDir D) {x : Fin k → F}
    (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂) : L₁ = L₂ :=
  (existsUnique_mem_parallelClassOfDir D x).unique ⟨h₁, hx₁⟩ ⟨h₂, hx₂⟩

/-- Distinct affine subspaces in `parallelClassOfDir D` have disjoint underlying point sets. -/
theorem disjoint_coe_of_mem_parallelClassOfDir {F : Type*} [Field F] {k : ℕ}
    {D : Submodule F (Fin k → F)} {L₁ L₂ : AffineSubspace F (Fin k → F)}
    (h₁ : L₁ ∈ parallelClassOfDir D) (h₂ : L₂ ∈ parallelClassOfDir D) (hne : L₁ ≠ L₂) :
    Disjoint (L₁ : Set (Fin k → F)) (L₂ : Set (Fin k → F)) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (eq_of_mem_parallelClassOfDir_of_mem h₁ h₂ hx₁ hx₂)

/-- Distinct lines in the same parallel line class have disjoint point sets. -/
theorem IsParallelLineClass.disjoint_coe_of_ne {F : Type*} [Field F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} (hK : IsParallelLineClass K)
    {L₁ L₂ : AffineSubspace F (Fin k → F)} (h₁ : L₁ ∈ K) (h₂ : L₂ ∈ K) (hne : L₁ ≠ L₂) :
    Disjoint (L₁ : Set (Fin k → F)) (L₂ : Set (Fin k → F)) := by
  rcases hK with ⟨D, _, rfl⟩; exact disjoint_coe_of_mem_parallelClassOfDir h₁ h₂ hne

/-- Characterization of `IsParallelLineClass` via `AffineSubspace.Parallel`: `K` is a parallel line
class iff `K = {L | L ∥ L₀}` for some affine line `L₀`. -/
theorem isParallelLineClass_iff_exists_parallel {F : Type*} [Field F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} :
    IsParallelLineClass K ↔
      ∃ L₀ : AffineSubspace F (Fin k → F), IsAffineLine L₀ ∧ K = {L | L ∥ L₀} := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    have h0 : AffineSubspace.mk' (0 : Fin k → F) D ≠ ⊥ :=
      (AffineSubspace.nonempty_iff_ne_bot _).mp (AffineSubspace.mk'_nonempty 0 D)
    refine ⟨AffineSubspace.mk' 0 D,
      ⟨AffineSubspace.mk'_nonempty 0 D, by rwa [AffineSubspace.direction_mk']⟩, ?_⟩
    ext L
    rw [mem_parallelClassOfDir, Set.mem_ofPred_eq,
      AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
      AffineSubspace.direction_mk', AffineSubspace.nonempty_iff_ne_bot]
    exact ⟨fun ⟨hL, hdir⟩ ↦ ⟨hdir, ⟨fun h ↦ False.elim (hL h), fun h ↦ False.elim (h0 h)⟩⟩,
      fun ⟨hdir, hbot⟩ ↦ ⟨fun h ↦ h0 (hbot.mp h), hdir⟩⟩
  · rintro ⟨L₀, ⟨hL₀ne, hL₀dim⟩, rfl⟩
    have h0 : L₀ ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot L₀).mp hL₀ne
    refine ⟨L₀.direction, hL₀dim, ?_⟩
    ext L
    rw [Set.mem_ofPred_eq, mem_parallelClassOfDir,
      AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
      AffineSubspace.nonempty_iff_ne_bot]
    exact ⟨fun ⟨hdir, hbot⟩ ↦ ⟨fun h ↦ h0 (hbot.mp h), hdir⟩,
      fun ⟨hL, hdir⟩ ↦ ⟨hdir, ⟨fun h ↦ False.elim (hL h), fun h ↦ False.elim (h0 h)⟩⟩⟩

/-- Canonical bijection between `parallelClassOfDir D` and `(Fin k → F) ⧸ D`. -/
noncomputable def parallelClassOfDirEquivQuotient {F : Type*} [Field F] {k : ℕ}
    (D : Submodule F (Fin k → F)) :
    parallelClassOfDir D ≃ ((Fin k → F) ⧸ D) :=
  (Equiv.ofBijective
    (Quotient.lift (fun x : Fin k → F ↦
        (⟨AffineSubspace.mk' x D, mk'_mem_parallelClassOfDir x D⟩ : parallelClassOfDir D))
      fun x y hxy ↦ Subtype.ext <| by
        rw [AffineSubspace.mk'_eq_mk'_iff, vsub_eq_sub]
        exact (Submodule.quotientRel_def D).mp hxy)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Submodule.Quotient.induction_on with | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with | _ y =>
      have hmk : AffineSubspace.mk' x D = AffineSubspace.mk' y D := Subtype.mk.inj hq
      rw [AffineSubspace.mk'_eq_mk'_iff, vsub_eq_sub] at hmk
      exact (Submodule.Quotient.eq D).mpr hmk,
     fun ⟨_, ⟨x, hx⟩, hdir⟩ ↦
      ⟨Submodule.Quotient.mk x, Subtype.ext (hdir ▸ AffineSubspace.mk'_eq hx)⟩⟩).symm

/-- Finite-type instance on `AffineSubspace F (Fin k → F)` over `[Fintype F]`. -/
noncomputable scoped instance instFintypeAffineSubspaceFinFun {F : Type*} [Field F] [Fintype F]
    {k : ℕ} : Fintype (AffineSubspace F (Fin k → F)) := by
  classical
  exact Fintype.ofInjective ((↑) : AffineSubspace F (Fin k → F) → Set (Fin k → F))
    SetLike.coe_injective

/-- Finite-type instance on any set of affine subspaces of `Fin k → F` over `[Fintype F]`. -/
noncomputable scoped instance instFintypeSetAffineSubspaceFinFun {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (S : Set (AffineSubspace F (Fin k → F))) : Fintype S := by
  classical
  exact Fintype.ofFinite S

/-- Over `[Fintype F]`, `Nat.card (parallelClassOfDir D) = (Fintype.card F) ^ (k - finrank F D)`. -/
theorem natCard_parallelClassOfDir {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (D : Submodule F (Fin k → F)) :
    Nat.card (parallelClassOfDir D) = (Fintype.card F) ^ (k - Module.finrank F D) := by
  classical
  let _ : Fintype ((Fin k → F) ⧸ D) := Fintype.ofFinite ((Fin k → F) ⧸ D)
  rw [Nat.card_congr (parallelClassOfDirEquivQuotient D), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := (Fin k → F) ⧸ D)]
  have hdim := D.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at hdim
  rw [show Module.finrank F ((Fin k → F) ⧸ D) = k - Module.finrank F D by omega]

/-- Over `[Fintype F]`, any parallel line class `K` in `Fin k → F` has size
`(Fintype.card F) ^ (k - 1)`. -/
theorem IsParallelLineClass.natCard_eq {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} (hK : IsParallelLineClass K) :
    Nat.card K = (Fintype.card F) ^ (k - 1) := by
  rcases hK with ⟨D, hD, rfl⟩; rw [natCard_parallelClassOfDir, hD]

/-- In dimension `k = 5`, every parallel line class in `Fin 5 → F` has `(Fintype.card F) ^ 4`
lines. -/
theorem IsParallelLineClass.natCard_eq_pow_four {F : Type*} [Field F] [Fintype F]
    {K : Set (AffineSubspace F (Fin 5 → F))} (hK : IsParallelLineClass K) :
    Nat.card K = (Fintype.card F) ^ 4 := hK.natCard_eq

/-- Every affine line in `Fin k → F` over `[Fintype F]` contains `Fintype.card F` points. -/
theorem IsAffineLine.natCard_points {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {L : AffineSubspace F (Fin k → F)} (hL : IsAffineLine L) :
    Nat.card L = Fintype.card F := by
  classical
  obtain ⟨⟨x₀, hx₀⟩, hdim⟩ := hL
  let e : L.direction ≃ L :=
    { toFun := fun v ↦ ⟨v.1 +ᵥ x₀, AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀⟩
      invFun := fun y ↦ ⟨y.1 -ᵥ x₀, AffineSubspace.vsub_mem_direction y.2 hx₀⟩
      left_inv := fun v ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  let _ : Fintype L.direction := Fintype.ofFinite L.direction
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := L.direction), hdim, pow_one]

/-- Every `1 ≤ k` admits at least one parallel line class in `Fin k → F`. -/
theorem exists_isParallelLineClass {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : Set (AffineSubspace F (Fin k → F)), IsParallelLineClass K := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let v : Fin k → F := Pi.single i₀ 1
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h i₀
  exact ⟨parallelClassOfDir (F ∙ v), F ∙ v, finrank_span_singleton hv, rfl⟩

end AffineLinesAndParallelClasses

/-! ### 2. Point–Line Bipartite Incidence Graph $G_{\mathscr{L}}(F)$ -/

section PointLineIncidenceGraph

/-- The **point–line bipartite incidence graph** $G_{\mathscr{L}}(F)$ between points `Fin k → F`
and lines in `ℒ : Set (AffineSubspace F (Fin k → F))`, where `.inl x` and `.inr ℓ` are adjacent iff
`x ∈ ℓ.1`. -/
def pointLineIncidenceGraph (F : Type*) [Field F] {k : ℕ}
    (ℒ : Set (AffineSubspace F (Fin k → F))) : SimpleGraph ((Fin k → F) ⊕ ℒ) where
  Adj
    | .inl x, .inr ℓ => x ∈ (ℓ.1 : AffineSubspace F (Fin k → F))
    | .inr ℓ, .inl x => x ∈ (ℓ.1 : AffineSubspace F (Fin k → F))
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

lemma pointLineIncidenceGraph_def (F : Type*) [Field F] {k : ℕ}
    (ℒ : Set (AffineSubspace F (Fin k → F))) (u v : (Fin k → F) ⊕ ℒ) :
    (pointLineIncidenceGraph F ℒ).Adj u v ↔
      match u, v with
      | .inl x, .inr ℓ => x ∈ (ℓ.1 : AffineSubspace F (Fin k → F))
      | .inr ℓ, .inl x => x ∈ (ℓ.1 : AffineSubspace F (Fin k → F))
      | _, _ => False := by cases u <;> cases v <;> rfl

@[simp, grind =]
lemma pointLineIncidenceGraph_adj_inl_inr {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {x : Fin k → F} {ℓ : ℒ} :
    (pointLineIncidenceGraph F ℒ).Adj (.inl x) (.inr ℓ) ↔
      x ∈ (ℓ.1 : AffineSubspace F (Fin k → F)) := Iff.rfl

@[simp, grind =]
lemma pointLineIncidenceGraph_adj_inr_inl {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {ℓ : ℒ} {x : Fin k → F} :
    (pointLineIncidenceGraph F ℒ).Adj (.inr ℓ) (.inl x) ↔
      x ∈ (ℓ.1 : AffineSubspace F (Fin k → F)) := Iff.rfl

@[simp]
lemma pointLineIncidenceGraph_adj_inl_inl {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {x y : Fin k → F} :
    ¬(pointLineIncidenceGraph F ℒ).Adj (.inl x) (.inl y) := id

@[simp]
lemma pointLineIncidenceGraph_adj_inr_inr {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {ℓ₁ ℓ₂ : ℒ} :
    ¬(pointLineIncidenceGraph F ℒ).Adj (.inr ℓ₁) (.inr ℓ₂) := id

/-- `pointLineIncidenceGraph F ℒ` is a spanning subgraph of the complete bipartite graph between
`Fin k → F` and `ℒ`. -/
theorem pointLineIncidenceGraph_le_completeBipartiteGraph (F : Type*) [Field F] {k : ℕ}
    (ℒ : Set (AffineSubspace F (Fin k → F))) :
    pointLineIncidenceGraph F ℒ ≤ completeBipartiteGraph (Fin k → F) ℒ :=
  fun u v huv ↦ by cases u <;> cases v <;> simp at huv ⊢

/-- `pointLineIncidenceGraph F ℒ` is bipartite. -/
theorem isBipartite_pointLineIncidenceGraph (F : Type*) [Field F] {k : ℕ}
    (ℒ : Set (AffineSubspace F (Fin k → F))) :
    (pointLineIncidenceGraph F ℒ).IsBipartite :=
  ⟨Coloring.mk (fun | .inl _ => 0 | .inr _ => 1)
    (fun {u v} huv ↦ by cases u <;> cases v <;> simp at huv ⊢)⟩

/-- Classical decidability of adjacency in `pointLineIncidenceGraph F ℒ`. -/
noncomputable scoped instance instDecidableRelPointLineIncidenceGraph {F : Type*} [Field F]
    {k : ℕ} (ℒ : Set (AffineSubspace F (Fin k → F))) :
    DecidableRel (pointLineIncidenceGraph F ℒ).Adj :=
  Classical.decRel _

/-- Canonical bijection between `Σ i, K i` and `⋃ i, K i` for an injective family of parallel line
classes. -/
noncomputable def iUnionParallelClassEquivSigma {F : Type*} [Field F] {k : ℕ} {ι : Type*}
    {K : ι → Set (AffineSubspace F (Fin k → F))} (hinj : Function.Injective K)
    (hK : ∀ i, IsParallelLineClass (K i)) :
    (Σ i : ι, K i) ≃ ↥(⋃ i : ι, K i) :=
  Equiv.ofBijective (fun p ↦ ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩)
    ⟨fun ⟨i₁, _, hL₁⟩ ⟨i₂, _, hL₂⟩ heq ↦ by
      have hLeq := Subtype.mk.inj heq; subst hLeq
      by_cases hij : i₁ = i₂
      · subst hij; rfl
      · exact False.elim <| Set.disjoint_left.mp
          ((hK i₁).disjoint_of_ne (hK i₂) fun hKeq ↦ hij (hinj hKeq)) hL₁ hL₂,
     fun ⟨L, hL⟩ ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hL; ⟨⟨i, L, hi⟩, rfl⟩⟩

/-- Cardinality of `⋃ i : ι, K i`: `Nat.card ℒ = Fintype.card ι * (Fintype.card F) ^ (k - 1)`. -/
theorem natCard_iUnion_parallelLineClasses {F : Type*} [Field F] [Fintype F] {k : ℕ} {ι : Type*}
    [Fintype ι] {K : ι → Set (AffineSubspace F (Fin k → F))} (hinj : Function.Injective K)
    (hK : ∀ i, IsParallelLineClass (K i)) :
    Nat.card ↥(⋃ i : ι, K i) = Fintype.card ι * (Fintype.card F) ^ (k - 1) := by
  rw [← Nat.card_congr (iUnionParallelClassEquivSigma hinj hK), Nat.card_sigma]
  simp_rw [(hK _).natCard_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- When `Fintype.card ι = Fintype.card F` and `1 ≤ k`, `Nat.card (⋃ i, K i) = q ^ k`. -/
theorem natCard_iUnion_parallelLineClasses_eq_pow {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) {ι : Type*} [Fintype ι] {K : ι → Set (AffineSubspace F (Fin k → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    (hcard : Fintype.card ι = Fintype.card F) :
    Nat.card ↥(⋃ i : ι, K i) = (Fintype.card F) ^ k := by
  rw [natCard_iUnion_parallelLineClasses hinj hK, hcard, ← pow_succ', Nat.sub_add_cancel hk]

/-- Every point `.inl x` in `pointLineIncidenceGraph F (⋃ i, K i)` has degree `Fintype.card ι`. -/
theorem degree_inl_pointLineIncidenceGraph_iUnion {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {ι : Type*} [Fintype ι] {K : ι → Set (AffineSubspace F (Fin k → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    [DecidableRel (pointLineIncidenceGraph F (⋃ i, K i)).Adj] (x : Fin k → F) :
    (pointLineIncidenceGraph F (⋃ i, K i)).degree (.inl x) = Fintype.card ι := by
  classical
  set ℒ := ⋃ i, K i
  set G := pointLineIncidenceGraph F ℒ
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_univ (α := ι)]
  symm
  let lineOf : ι → ℒ := fun i ↦
    ⟨Classical.choose ((hK i).existsUnique_line_mem x).exists,
      Set.mem_iUnion.mpr ⟨i, (Classical.choose_spec ((hK i).existsUnique_line_mem x).exists).1⟩⟩
  have hline_mem : ∀ i, x ∈ (lineOf i).1 := fun i ↦
    (Classical.choose_spec ((hK i).existsUnique_line_mem x).exists).2
  have hline_class : ∀ i, (lineOf i).1 ∈ K i := fun i ↦
    (Classical.choose_spec ((hK i).existsUnique_line_mem x).exists).1
  refine Finset.card_bij (fun (i : ι) _ ↦ (.inr (lineOf i) : (Fin k → F) ⊕ ℒ)) ?_ ?_ ?_
  · intro i _; rw [mem_neighborFinset]; exact hline_mem i
  · intro i₁ _ i₂ _ heq
    have hL : (lineOf i₁).1 = (lineOf i₂).1 := Subtype.mk.inj (Sum.inr.inj heq)
    by_contra hne
    exact Set.disjoint_left.mp
      ((hK i₁).disjoint_of_ne (hK i₂) fun hKeq ↦ hne (hinj hKeq))
      (hline_class i₁) (hL ▸ hline_class i₂)
  · intro v hv
    rw [mem_neighborFinset] at hv
    rcases v with _ | ⟨L, hL⟩
    · exact False.elim hv
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
      have hu := ((hK i).existsUnique_line_mem x).unique ⟨hi, hv⟩ ⟨hline_class i, hline_mem i⟩
      exact ⟨i, Finset.mem_univ i, congrArg Sum.inr (Subtype.ext hu.symm)⟩

/-- Number of edges in `pointLineIncidenceGraph F (⋃ i, K i)`:
`#G.edgeFinset = Fintype.card ι * (Fintype.card F) ^ k`. -/
theorem card_edgeFinset_pointLineIncidenceGraph_iUnion {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {ι : Type*} [Fintype ι] {K : ι → Set (AffineSubspace F (Fin k → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    [DecidableRel (pointLineIncidenceGraph F (⋃ i, K i)).Adj] :
    #(pointLineIncidenceGraph F (⋃ i, K i)).edgeFinset =
      Fintype.card ι * (Fintype.card F) ^ k := by
  rw [← sum_degree_inl_eq_card_edgeFinset
    (pointLineIncidenceGraph_le_completeBipartiteGraph F (⋃ i, K i))]
  simp_rw [degree_inl_pointLineIncidenceGraph_iUnion hinj hK]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    mul_comm]

/-- When `Fintype.card ι = Fintype.card F`, `#G.edgeFinset = (Fintype.card F) ^ (k + 1)`. -/
theorem card_edgeFinset_pointLineIncidenceGraph_iUnion_eq_pow {F : Type*} [Field F] [Fintype F]
    {k : ℕ} {ι : Type*} [Fintype ι] {K : ι → Set (AffineSubspace F (Fin k → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    (hcard : Fintype.card ι = Fintype.card F)
    [DecidableRel (pointLineIncidenceGraph F (⋃ i, K i)).Adj] :
    #(pointLineIncidenceGraph F (⋃ i, K i)).edgeFinset = (Fintype.card F) ^ (k + 1) := by
  rw [card_edgeFinset_pointLineIncidenceGraph_iUnion hinj hK, hcard, ← pow_succ']

/-- Specialization to `k = 5` and `Fintype.card ι = Fintype.card F`: `#G.edgeFinset = q ^ 6`. -/
theorem card_edgeFinset_pointLineIncidenceGraph_iUnion_fin_five {F : Type*} [Field F] [Fintype F]
    {ι : Type*} [Fintype ι] {K : ι → Set (AffineSubspace F (Fin 5 → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    (hcard : Fintype.card ι = Fintype.card F)
    [DecidableRel (pointLineIncidenceGraph F (⋃ i, K i)).Adj] :
    #(pointLineIncidenceGraph F (⋃ i, K i)).edgeFinset = (Fintype.card F) ^ 6 :=
  card_edgeFinset_pointLineIncidenceGraph_iUnion_eq_pow hinj hK hcard

end PointLineIncidenceGraph

/-! ### 3. Planar Decomposition of the Line-Intersection Graph -/

section PlanarDecomposition

/-- The **bipartite line-intersection graph** between `K₁` and `K₂`, where `.inl ℓ₁` and `.inr ℓ₂`
are adjacent iff `ℓ₁.1` and `ℓ₂.1` share at least one point. -/
def lineIntersectionGraph {F : Type*} [Field F] {k : ℕ}
    (K₁ K₂ : Set (AffineSubspace F (Fin k → F))) : SimpleGraph (K₁ ⊕ K₂) where
  Adj
    | .inl ℓ₁, .inr ℓ₂ => ((ℓ₁.1 : Set (Fin k → F)) ∩ (ℓ₂.1 : Set (Fin k → F))).Nonempty
    | .inr ℓ₂, .inl ℓ₁ => ((ℓ₁.1 : Set (Fin k → F)) ∩ (ℓ₂.1 : Set (Fin k → F))).Nonempty
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

lemma lineIntersectionGraph_def {F : Type*} [Field F] {k : ℕ}
    (K₁ K₂ : Set (AffineSubspace F (Fin k → F))) (u v : K₁ ⊕ K₂) :
    (lineIntersectionGraph K₁ K₂).Adj u v ↔
      match u, v with
      | .inl ℓ₁, .inr ℓ₂ => ((ℓ₁.1 : Set (Fin k → F)) ∩ (ℓ₂.1 : Set (Fin k → F))).Nonempty
      | .inr ℓ₂, .inl ℓ₁ => ((ℓ₁.1 : Set (Fin k → F)) ∩ (ℓ₂.1 : Set (Fin k → F))).Nonempty
      | _, _ => False := by cases u <;> cases v <;> rfl

@[simp, grind =]
lemma lineIntersectionGraph_adj_inl_inr {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {ℓ₁ : K₁} {ℓ₂ : K₂} :
    (lineIntersectionGraph K₁ K₂).Adj (.inl ℓ₁) (.inr ℓ₂) ↔
      ((ℓ₁.1 : Set (Fin k → F)) ∩ (ℓ₂.1 : Set (Fin k → F))).Nonempty := Iff.rfl

@[simp, grind =]
lemma lineIntersectionGraph_adj_inr_inl {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {ℓ₂ : K₂} {ℓ₁ : K₁} :
    (lineIntersectionGraph K₁ K₂).Adj (.inr ℓ₂) (.inl ℓ₁) ↔
      ((ℓ₁.1 : Set (Fin k → F)) ∩ (ℓ₂.1 : Set (Fin k → F))).Nonempty := Iff.rfl

@[simp]
lemma lineIntersectionGraph_adj_inl_inl {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {ℓ₁ ℓ₁' : K₁} :
    ¬(lineIntersectionGraph K₁ K₂).Adj (.inl ℓ₁) (.inl ℓ₁') := id

@[simp]
lemma lineIntersectionGraph_adj_inr_inr {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {ℓ₂ ℓ₂' : K₂} :
    ¬(lineIntersectionGraph K₁ K₂).Adj (.inr ℓ₂) (.inr ℓ₂') := id

/-- The set of **common affine 2-planes** containing at least one line from `K₁` and at least one
line from `K₂`. -/
def commonPlanes {F : Type*} [Field F] {k : ℕ}
    (K₁ K₂ : Set (AffineSubspace F (Fin k → F))) : Set (AffineSubspace F (Fin k → F)) :=
  {P : AffineSubspace F (Fin k → F) |
    IsAffinePlane P ∧ (∃ ℓ₁ ∈ K₁, ℓ₁ ≤ P) ∧ (∃ ℓ₂ ∈ K₂, ℓ₂ ≤ P)}

lemma commonPlanes_def {F : Type*} [Field F] {k : ℕ}
    (K₁ K₂ : Set (AffineSubspace F (Fin k → F))) :
    commonPlanes K₁ K₂ =
      {P : AffineSubspace F (Fin k → F) |
        IsAffinePlane P ∧ (∃ ℓ₁ ∈ K₁, ℓ₁ ≤ P) ∧ (∃ ℓ₂ ∈ K₂, ℓ₂ ≤ P)} := rfl

@[simp, grind =]
lemma mem_commonPlanes {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {P : AffineSubspace F (Fin k → F)} :
    P ∈ commonPlanes K₁ K₂ ↔
      IsAffinePlane P ∧ (∃ ℓ₁ ∈ K₁, ℓ₁ ≤ P) ∧ (∃ ℓ₂ ∈ K₂, ℓ₂ ≤ P) := Iff.rfl

/-- The subset $\mathscr{K}(P)$ of lines from `K` lying entirely inside `P`. -/
def linesInPlane {F : Type*} [Field F] {k : ℕ}
    (K : Set (AffineSubspace F (Fin k → F))) (P : AffineSubspace F (Fin k → F)) :
    Set (AffineSubspace F (Fin k → F)) := {ℓ ∈ K | ℓ ≤ P}

lemma linesInPlane_def {F : Type*} [Field F] {k : ℕ}
    (K : Set (AffineSubspace F (Fin k → F))) (P : AffineSubspace F (Fin k → F)) :
    linesInPlane K P = {ℓ ∈ K | ℓ ≤ P} := rfl

@[simp, grind =]
lemma mem_linesInPlane {F : Type*} [Field F] {k : ℕ}
    {K : Set (AffineSubspace F (Fin k → F))} {P ℓ : AffineSubspace F (Fin k → F)} :
    ℓ ∈ linesInPlane K P ↔ ℓ ∈ K ∧ ℓ ≤ P := Iff.rfl

private lemma disjoint_and_finrank_sup_of_one_dim_ne {F : Type*} [Field F] {k : ℕ}
    {D₁ D₂ : Submodule F (Fin k → F)} (hD₁ : Module.finrank F D₁ = 1)
    (hD₂ : Module.finrank F D₂ = 1) (hne : D₁ ≠ D₂) :
    Disjoint D₁ D₂ ∧ Module.finrank F (D₁ ⊔ D₂ : Submodule F (Fin k → F)) = 2 := by
  have hinf_le : Module.finrank F (D₁ ⊓ D₂ : Submodule F (Fin k → F)) ≤ 1 :=
    (Submodule.finrank_mono inf_le_left).trans_eq hD₁
  have hinf_ne_one : Module.finrank F (D₁ ⊓ D₂ : Submodule F (Fin k → F)) ≠ 1 := fun h1 ↦
    hne <| (Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hD₁.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hD₂.symm))
  have hinf_zero : Module.finrank F (D₁ ⊓ D₂ : Submodule F (Fin k → F)) = 0 := by omega
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq D₁ D₂
  rw [hinf_zero, hD₁, hD₂] at hmod
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf_zero), by omega⟩

/-- For distinct `1`-dimensional directions `D₁, D₂`, `commonPlanes` equals
`parallelClassOfDir (D₁ ⊔ D₂)`. -/
theorem commonPlanes_parallelClassOfDir_eq {F : Type*} [Field F] {k : ℕ}
    {D₁ D₂ : Submodule F (Fin k → F)} (hD₁ : Module.finrank F D₁ = 1)
    (hD₂ : Module.finrank F D₂ = 1) (hne : D₁ ≠ D₂) :
    commonPlanes (parallelClassOfDir D₁) (parallelClassOfDir D₂) =
      parallelClassOfDir (D₁ ⊔ D₂) := by
  obtain ⟨_, hsup⟩ := disjoint_and_finrank_sup_of_one_dim_ne hD₁ hD₂ hne
  ext P
  rw [mem_commonPlanes, mem_parallelClassOfDir, isAffinePlane_iff]
  refine ⟨fun ⟨⟨hPne, hPdim⟩, ⟨ℓ₁, hℓ₁, hℓ₁P⟩, ⟨ℓ₂, hℓ₂, hℓ₂P⟩⟩ ↦
    ⟨hPne, (Submodule.eq_of_le_of_finrank_eq
      (sup_le (hℓ₁.2 ▸ AffineSubspace.direction_le hℓ₁P)
        (hℓ₂.2 ▸ AffineSubspace.direction_le hℓ₂P))
      (hsup.trans hPdim.symm)).symm⟩,
    fun ⟨⟨x₀, hx₀⟩, hPdir⟩ ↦ ?_⟩
  have hP_eq : P = AffineSubspace.mk' x₀ (D₁ ⊔ D₂) := hPdir ▸ (AffineSubspace.mk'_eq hx₀).symm
  exact ⟨⟨⟨x₀, hx₀⟩, hPdir.symm ▸ hsup⟩,
    ⟨AffineSubspace.mk' x₀ D₁, mk'_mem_parallelClassOfDir x₀ D₁,
      hP_eq ▸ (AffineSubspace.mk'_le_mk'_iff x₀).mpr le_sup_left⟩,
    ⟨AffineSubspace.mk' x₀ D₂, mk'_mem_parallelClassOfDir x₀ D₂,
      hP_eq ▸ (AffineSubspace.mk'_le_mk'_iff x₀).mpr le_sup_right⟩⟩

/-- Over `[Fintype F]`, two distinct parallel line classes in `Fin k → F` determine
`(Fintype.card F) ^ (k - 2)` common affine `2`-planes. -/
theorem natCard_commonPlanes {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) :
    Nat.card (commonPlanes K₁ K₂) = (Fintype.card F) ^ (k - 2) := by
  rcases hK₁ with ⟨D₁, hD₁, rfl⟩; rcases hK₂ with ⟨D₂, hD₂, rfl⟩
  have hDne : D₁ ≠ D₂ := fun h ↦ hne (h ▸ rfl)
  obtain ⟨_, hsup⟩ := disjoint_and_finrank_sup_of_one_dim_ne hD₁ hD₂ hDne
  rw [commonPlanes_parallelClassOfDir_eq hD₁ hD₂ hDne, natCard_parallelClassOfDir, hsup]

/-- In dimension `k = 5`, two distinct parallel line classes determine `q ^ 3` common `2`-planes. -/
theorem natCard_commonPlanes_fin_five {F : Type*} [Field F] [Fintype F]
    {K₁ K₂ : Set (AffineSubspace F (Fin 5 → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) :
    Nat.card (commonPlanes K₁ K₂) = (Fintype.card F) ^ 3 := natCard_commonPlanes hK₁ hK₂ hne

/-- Every line `ℓ₁ ∈ K₁` belongs to a unique common `2`-plane `P ∈ commonPlanes K₁ K₂`. -/
theorem existsUnique_commonPlane_left {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) {ℓ₁ : AffineSubspace F (Fin k → F)}
    (hℓ₁ : ℓ₁ ∈ K₁) :
    ∃! P : AffineSubspace F (Fin k → F), P ∈ commonPlanes K₁ K₂ ∧ ℓ₁ ≤ P := by
  rcases hK₁ with ⟨D₁, hD₁, rfl⟩; rcases hK₂ with ⟨D₂, hD₂, rfl⟩
  have hDne : D₁ ≠ D₂ := fun h ↦ hne (h ▸ rfl)
  rw [commonPlanes_parallelClassOfDir_eq hD₁ hD₂ hDne]
  obtain ⟨⟨x₀, hx₀⟩, hdir₁⟩ := hℓ₁
  have hℓ₁_eq : ℓ₁ = AffineSubspace.mk' x₀ D₁ := hdir₁ ▸ (AffineSubspace.mk'_eq hx₀).symm
  exact ⟨AffineSubspace.mk' x₀ (D₁ ⊔ D₂),
    ⟨mk'_mem_parallelClassOfDir x₀ (D₁ ⊔ D₂),
      hℓ₁_eq ▸ (AffineSubspace.mk'_le_mk'_iff x₀).mpr le_sup_left⟩,
    fun _ ⟨⟨_, hPdir⟩, hle⟩ ↦ hPdir ▸ (AffineSubspace.mk'_eq (hle hx₀)).symm⟩

/-- Every line `ℓ₂ ∈ K₂` belongs to a unique common `2`-plane `P ∈ commonPlanes K₁ K₂`. -/
theorem existsUnique_commonPlane_right {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) {ℓ₂ : AffineSubspace F (Fin k → F)}
    (hℓ₂ : ℓ₂ ∈ K₂) :
    ∃! P : AffineSubspace F (Fin k → F), P ∈ commonPlanes K₁ K₂ ∧ ℓ₂ ≤ P := by
  have hsymm : commonPlanes K₁ K₂ = commonPlanes K₂ K₁ := by
    ext P; simp only [mem_commonPlanes]; tauto
  rw [hsymm]; exact existsUnique_commonPlane_left hK₂ hK₁ hne.symm hℓ₂

/-- Any two lines in `linesInPlane K₁ P` and `linesInPlane K₂ P` for `P ∈ commonPlanes K₁ K₂`
intersect in a unique point `x : Fin k → F`. -/
theorem existsUnique_inter_of_mem_linesInPlane {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) {P : AffineSubspace F (Fin k → F)}
    (hP : P ∈ commonPlanes K₁ K₂) {ℓ₁ ℓ₂ : AffineSubspace F (Fin k → F)}
    (hℓ₁ : ℓ₁ ∈ linesInPlane K₁ P) (hℓ₂ : ℓ₂ ∈ linesInPlane K₂ P) :
    ∃! x : Fin k → F, x ∈ ℓ₁ ∧ x ∈ ℓ₂ := by
  rcases hK₁ with ⟨D₁, hD₁, rfl⟩; rcases hK₂ with ⟨D₂, hD₂, rfl⟩
  have hDne : D₁ ≠ D₂ := fun h ↦ hne (h ▸ rfl)
  obtain ⟨hdisj, _⟩ := disjoint_and_finrank_sup_of_one_dim_ne hD₁ hD₂ hDne
  rw [commonPlanes_parallelClassOfDir_eq hD₁ hD₂ hDne] at hP
  obtain ⟨⟨⟨x₁, hx₁⟩, hdir₁⟩, hle₁⟩ := hℓ₁
  obtain ⟨⟨⟨x₂, hx₂⟩, hdir₂⟩, hle₂⟩ := hℓ₂
  obtain ⟨v₁, hv₁, v₂, hv₂, hvsum⟩ := Submodule.mem_sup.mp
    (hP.2 ▸ AffineSubspace.vsub_mem_direction (hle₂ hx₂) (hle₁ hx₁))
  let x : Fin k → F := v₁ +ᵥ x₁
  have hx_eq : x = (-v₂) +ᵥ x₂ := by
    change v₁ + x₁ = -v₂ + x₂
    have hvsum' : v₁ + v₂ = x₂ - x₁ := hvsum
    calc
      v₁ + x₁ = (v₁ + v₂) + x₁ - v₂ := by abel
      _ = (x₂ - x₁) + x₁ - v₂ := by rw [hvsum']
      _ = -v₂ + x₂ := by abel
  have hx_mem₁ : x ∈ ℓ₁ := AffineSubspace.vadd_mem_of_mem_direction (hdir₁.symm ▸ hv₁) hx₁
  have hx_mem₂ : x ∈ ℓ₂ :=
    hx_eq ▸ AffineSubspace.vadd_mem_of_mem_direction (hdir₂.symm ▸ D₂.neg_mem hv₂) hx₂
  refine ⟨x, ⟨hx_mem₁, hx_mem₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ vsub_eq_zero_iff_eq.mp ?_⟩
  exact Submodule.disjoint_def.mp hdisj (y -ᵥ x)
    (hdir₁ ▸ AffineSubspace.vsub_mem_direction hy₁ hx_mem₁)
    (hdir₂ ▸ AffineSubspace.vsub_mem_direction hy₂ hx_mem₂)

/-- Two lines `ℓ₁ ∈ K₁` and `ℓ₂ ∈ K₂` intersect iff they lie in a common plane of
`commonPlanes K₁ K₂`. -/
theorem inter_nonempty_iff_exists_commonPlane {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂)
    {ℓ₁ ℓ₂ : AffineSubspace F (Fin k → F)} (hℓ₁ : ℓ₁ ∈ K₁) (hℓ₂ : ℓ₂ ∈ K₂) :
    ((ℓ₁ : Set (Fin k → F)) ∩ (ℓ₂ : Set (Fin k → F))).Nonempty ↔
      ∃ P ∈ commonPlanes K₁ K₂, ℓ₁ ≤ P ∧ ℓ₂ ≤ P := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    rcases hK₁ with ⟨D₁, hD₁, rfl⟩; rcases hK₂ with ⟨D₂, hD₂, rfl⟩
    have hDne : D₁ ≠ D₂ := fun h ↦ hne (h ▸ rfl)
    have h1 : ℓ₁ = AffineSubspace.mk' x D₁ := hℓ₁.2 ▸ (AffineSubspace.mk'_eq hx₁).symm
    have h2 : ℓ₂ = AffineSubspace.mk' x D₂ := hℓ₂.2 ▸ (AffineSubspace.mk'_eq hx₂).symm
    exact ⟨AffineSubspace.mk' x (D₁ ⊔ D₂),
      (commonPlanes_parallelClassOfDir_eq hD₁ hD₂ hDne).symm ▸
        mk'_mem_parallelClassOfDir x (D₁ ⊔ D₂),
      h1 ▸ (AffineSubspace.mk'_le_mk'_iff x).mpr le_sup_left,
      h2 ▸ (AffineSubspace.mk'_le_mk'_iff x).mpr le_sup_right⟩
  · rintro ⟨P, hP, hle₁, hle₂⟩
    obtain ⟨x, ⟨hx₁, hx₂⟩, _⟩ :=
      existsUnique_inter_of_mem_linesInPlane hK₁ hK₂ hne hP ⟨hℓ₁, hle₁⟩ ⟨hℓ₂, hle₂⟩
    exact ⟨x, hx₁, hx₂⟩

/-- Lines from `K₁` and `K₂` lying in distinct planes of `commonPlanes K₁ K₂` are skew
(disjoint). -/
theorem disjoint_coe_of_commonPlanes_ne {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂)
    {P₁ P₂ : AffineSubspace F (Fin k → F)} (hP₁ : P₁ ∈ commonPlanes K₁ K₂)
    (hP₂ : P₂ ∈ commonPlanes K₁ K₂) (hPne : P₁ ≠ P₂)
    {ℓ₁ ℓ₂ : AffineSubspace F (Fin k → F)} (hℓ₁ : ℓ₁ ∈ linesInPlane K₁ P₁)
    (hℓ₂ : ℓ₂ ∈ linesInPlane K₂ P₂) :
    Disjoint (ℓ₁ : Set (Fin k → F)) (ℓ₂ : Set (Fin k → F)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hinter
  obtain ⟨P, hP, hle₁, hle₂⟩ :=
    (inter_nonempty_iff_exists_commonPlane hK₁ hK₂ hne hℓ₁.1 hℓ₂.1).mp hinter
  have heq₁ := (existsUnique_commonPlane_left hK₁ hK₂ hne hℓ₁.1).unique ⟨hP, hle₁⟩ ⟨hP₁, hℓ₁.2⟩
  have heq₂ := (existsUnique_commonPlane_right hK₁ hK₂ hne hℓ₂.1).unique ⟨hP, hle₂⟩ ⟨hP₂, hℓ₂.2⟩
  exact hPne (heq₁.symm.trans heq₂)

/-- Over `[Fintype F]`, every `P ∈ commonPlanes K₁ K₂` contains `Fintype.card F` lines from `K₁`. -/
theorem natCard_linesInPlane_left {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) {P : AffineSubspace F (Fin k → F)}
    (hP : P ∈ commonPlanes K₁ K₂) :
    Nat.card (linesInPlane K₁ P) = Fintype.card F := by
  classical
  obtain ⟨_, ⟨ℓ₂, hℓ₂K, hℓ₂P⟩⟩ := hP.2
  rw [← (hK₂.isAffineLine_of_mem hℓ₂K).natCard_points]
  refine Nat.card_congr <| Equiv.ofBijective
    (fun (ℓ₁ : linesInPlane K₁ P) ↦
      let hEx := (existsUnique_inter_of_mem_linesInPlane hK₁ hK₂ hne hP ℓ₁.2 ⟨hℓ₂K, hℓ₂P⟩).exists
      (⟨Classical.choose hEx, (Classical.choose_spec hEx).2⟩ : ℓ₂))
    ⟨fun a b hab ↦ by
      let hExa := (existsUnique_inter_of_mem_linesInPlane hK₁ hK₂ hne hP a.2 ⟨hℓ₂K, hℓ₂P⟩).exists
      let hExb := (existsUnique_inter_of_mem_linesInPlane hK₁ hK₂ hne hP b.2 ⟨hℓ₂K, hℓ₂P⟩).exists
      have hx : Classical.choose hExa = Classical.choose hExb := Subtype.mk.inj hab
      exact Subtype.ext ((hK₁.existsUnique_line_mem _).unique
        ⟨a.2.1, (Classical.choose_spec hExa).1⟩ ⟨b.2.1, hx ▸ (Classical.choose_spec hExb).1⟩),
     fun ⟨x, hx₂⟩ ↦ by
      have hxP : x ∈ P := hℓ₂P hx₂
      rcases hK₁ with ⟨D₁, hD₁, rfl⟩; rcases hK₂ with ⟨D₂, hD₂, rfl⟩
      have hDne : D₁ ≠ D₂ := fun h ↦ hne (h ▸ rfl)
      have hP' := (commonPlanes_parallelClassOfDir_eq hD₁ hD₂ hDne) ▸ hP
      have hP_eq : P = AffineSubspace.mk' x (D₁ ⊔ D₂) :=
        hP'.2 ▸ (AffineSubspace.mk'_eq hxP).symm
      have hℓ₁_mem : AffineSubspace.mk' x D₁ ∈ linesInPlane (parallelClassOfDir D₁) P :=
        ⟨mk'_mem_parallelClassOfDir x D₁, hP_eq ▸ (AffineSubspace.mk'_le_mk'_iff x).mpr le_sup_left⟩
      refine ⟨⟨AffineSubspace.mk' x D₁, hℓ₁_mem⟩, Subtype.ext ?_⟩
      have hu := existsUnique_inter_of_mem_linesInPlane ⟨D₁, hD₁, rfl⟩ ⟨D₂, hD₂, rfl⟩ hne hP
        hℓ₁_mem ⟨hℓ₂K, hℓ₂P⟩
      exact hu.unique (Classical.choose_spec hu.exists) ⟨AffineSubspace.self_mem_mk' x D₁, hx₂⟩⟩

/-- Over `[Fintype F]`, every `P ∈ commonPlanes K₁ K₂` contains `Fintype.card F` lines from `K₂`. -/
theorem natCard_linesInPlane_right {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) {P : AffineSubspace F (Fin k → F)}
    (hP : P ∈ commonPlanes K₁ K₂) :
    Nat.card (linesInPlane K₂ P) = Fintype.card F :=
  natCard_linesInPlane_left hK₂ hK₁ hne.symm ⟨hP.1, hP.2.2, hP.2.1⟩

private lemma not_sigmaGraph_completeBipartite_inl {α : Type*} (A B : α → Type*) {a b : α}
    (x : A a) (y : A b) :
    ¬(sigmaGraph (fun i ↦ completeBipartiteGraph (A i) (B i))).Adj ⟨a, .inl x⟩ ⟨b, .inl y⟩ := by
  rw [sigmaGraph_adj_mk]; rintro ⟨rfl, hadj⟩; simp [completeBipartiteGraph_adj] at hadj

private lemma not_sigmaGraph_completeBipartite_inr {α : Type*} (A B : α → Type*) {a b : α}
    (x : B a) (y : B b) :
    ¬(sigmaGraph (fun i ↦ completeBipartiteGraph (A i) (B i))).Adj ⟨a, .inr x⟩ ⟨b, .inr y⟩ := by
  rw [sigmaGraph_adj_mk]; rintro ⟨rfl, hadj⟩; simp [completeBipartiteGraph_adj] at hadj

private lemma sigmaGraph_completeBipartite_inl_inr {α : Type*} (A B : α → Type*) {a b : α}
    (h : a = b) (x : A a) (y : B b) :
    (sigmaGraph (fun i ↦ completeBipartiteGraph (A i) (B i))).Adj ⟨a, .inl x⟩ ⟨b, .inr y⟩ := by
  subst h; rw [sigmaGraph_adj_mk_mk]; simp [completeBipartiteGraph_adj]

private lemma sigmaGraph_completeBipartite_inr_inl {α : Type*} (A B : α → Type*) {a b : α}
    (h : a = b) (x : B a) (y : A b) :
    (sigmaGraph (fun i ↦ completeBipartiteGraph (A i) (B i))).Adj ⟨a, .inr x⟩ ⟨b, .inl y⟩ := by
  subst h; rw [sigmaGraph_adj_mk_mk]; simp [completeBipartiteGraph_adj]

/-- Explicit graph isomorphism decomposing `lineIntersectionGraph K₁ K₂` into the disjoint union
(`SimpleGraph.sigmaGraph`) over `P : commonPlanes K₁ K₂` of `completeBipartiteGraph
(linesInPlane K₁ P.1) (linesInPlane K₂ P.1)`. -/
noncomputable def lineIntersectionGraphIsoSigma {F : Type*} [Field F] {k : ℕ}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) :
    lineIntersectionGraph K₁ K₂ ≃g
      sigmaGraph (fun P : commonPlanes K₁ K₂ ↦
        completeBipartiteGraph (linesInPlane K₁ P.1) (linesInPlane K₂ P.1)) where
  toFun
    | .inl ℓ₁ =>
      let hEx := (existsUnique_commonPlane_left hK₁ hK₂ hne ℓ₁.2).exists
      ⟨⟨Classical.choose hEx, (Classical.choose_spec hEx).1⟩,
        .inl ⟨ℓ₁.1, ℓ₁.2, (Classical.choose_spec hEx).2⟩⟩
    | .inr ℓ₂ =>
      let hEx := (existsUnique_commonPlane_right hK₁ hK₂ hne ℓ₂.2).exists
      ⟨⟨Classical.choose hEx, (Classical.choose_spec hEx).1⟩,
        .inr ⟨ℓ₂.1, ℓ₂.2, (Classical.choose_spec hEx).2⟩⟩
  invFun
    | ⟨_, .inl ℓ₁⟩ => .inl ⟨ℓ₁.1, ℓ₁.2.1⟩
    | ⟨_, .inr ℓ₂⟩ => .inr ⟨ℓ₂.1, ℓ₂.2.1⟩
  left_inv := fun | .inl _ => rfl | .inr _ => rfl
  right_inv
    | ⟨⟨P, hP⟩, .inl ⟨ℓ₁, hℓ₁K, hℓ₁P⟩⟩ => by
      have hEx := (existsUnique_commonPlane_left hK₁ hK₂ hne hℓ₁K).exists
      have hPeq := (existsUnique_commonPlane_left hK₁ hK₂ hne hℓ₁K).unique
        (Classical.choose_spec hEx) ⟨hP, hℓ₁P⟩
      refine Sigma.ext (Subtype.ext hPeq) ?_; subst hPeq; rfl
    | ⟨⟨P, hP⟩, .inr ⟨ℓ₂, hℓ₂K, hℓ₂P⟩⟩ => by
      have hEx := (existsUnique_commonPlane_right hK₁ hK₂ hne hℓ₂K).exists
      have hPeq := (existsUnique_commonPlane_right hK₁ hK₂ hne hℓ₂K).unique
        (Classical.choose_spec hEx) ⟨hP, hℓ₂P⟩
      refine Sigma.ext (Subtype.ext hPeq) ?_; subst hPeq; rfl
  map_rel_iff' {u v} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases u with ℓ₁ | ℓ₂ <;> rcases v with ℓ₁' | ℓ₂'
    · simp only [lineIntersectionGraph_adj_inl_inl, iff_false]
      exact not_sigmaGraph_completeBipartite_inl
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₁ P.1)
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₂ P.1) _ _
    · simp only [lineIntersectionGraph_adj_inl_inr]
      let hEx₁ := (existsUnique_commonPlane_left hK₁ hK₂ hne ℓ₁.2).exists
      let hEx₂ := (existsUnique_commonPlane_right hK₁ hK₂ hne ℓ₂'.2).exists
      have hspec₁ := Classical.choose_spec hEx₁
      have hspec₂ := Classical.choose_spec hEx₂
      refine ⟨fun ⟨hPeq, _⟩ ↦
        (inter_nonempty_iff_exists_commonPlane hK₁ hK₂ hne ℓ₁.2 ℓ₂'.2).mpr
          ⟨Classical.choose hEx₁, hspec₁.1, hspec₁.2, (Subtype.mk.inj hPeq) ▸ hspec₂.2⟩,
        fun hinter ↦ ?_⟩
      obtain ⟨P, hP, hle₁, hle₂⟩ :=
        (inter_nonempty_iff_exists_commonPlane hK₁ hK₂ hne ℓ₁.2 ℓ₂'.2).mp hinter
      have heq₁ := (existsUnique_commonPlane_left hK₁ hK₂ hne ℓ₁.2).unique hspec₁ ⟨hP, hle₁⟩
      have heq₂ := (existsUnique_commonPlane_right hK₁ hK₂ hne ℓ₂'.2).unique hspec₂ ⟨hP, hle₂⟩
      exact sigmaGraph_completeBipartite_inl_inr
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₁ P.1)
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₂ P.1)
        (Subtype.ext (heq₁.trans heq₂.symm)) _ _
    · simp only [lineIntersectionGraph_adj_inr_inl]
      let hEx₂ := (existsUnique_commonPlane_right hK₁ hK₂ hne ℓ₂.2).exists
      let hEx₁ := (existsUnique_commonPlane_left hK₁ hK₂ hne ℓ₁'.2).exists
      have hspec₂ := Classical.choose_spec hEx₂
      have hspec₁ := Classical.choose_spec hEx₁
      refine ⟨fun ⟨hPeq, _⟩ ↦
        (inter_nonempty_iff_exists_commonPlane hK₁ hK₂ hne ℓ₁'.2 ℓ₂.2).mpr
          ⟨Classical.choose hEx₁, hspec₁.1, hspec₁.2, (Subtype.mk.inj hPeq) ▸ hspec₂.2⟩,
        fun hinter ↦ ?_⟩
      obtain ⟨P, hP, hle₁, hle₂⟩ :=
        (inter_nonempty_iff_exists_commonPlane hK₁ hK₂ hne ℓ₁'.2 ℓ₂.2).mp hinter
      have heq₁ := (existsUnique_commonPlane_left hK₁ hK₂ hne ℓ₁'.2).unique hspec₁ ⟨hP, hle₁⟩
      have heq₂ := (existsUnique_commonPlane_right hK₁ hK₂ hne ℓ₂.2).unique hspec₂ ⟨hP, hle₂⟩
      exact sigmaGraph_completeBipartite_inr_inl
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₁ P.1)
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₂ P.1)
        (Subtype.ext (heq₂.trans heq₁.symm)) _ _
    · simp only [lineIntersectionGraph_adj_inr_inr, iff_false]
      exact not_sigmaGraph_completeBipartite_inr
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₁ P.1)
        (fun P : commonPlanes K₁ K₂ ↦ linesInPlane K₂ P.1) _ _

/-- In dimension `k = 5` over `[Fintype F]` of size `q = Fintype.card F`, the bipartite
line-intersection graph between two distinct parallel line classes `K₁` and `K₂` is isomorphic to
the disjoint union of `q ^ 3` copies of $K_{q, q}$. -/
noncomputable def lineIntersectionGraphIsoFinFive {F : Type*} [Field F] [Fintype F]
    {K₁ K₂ : Set (AffineSubspace F (Fin 5 → F))} (hK₁ : IsParallelLineClass K₁)
    (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂) :
    lineIntersectionGraph K₁ K₂ ≃g
      sigmaGraph (fun _ : Fin ((Fintype.card F) ^ 3) ↦
        completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) := by
  classical
  have hPlanes : Fintype.card (commonPlanes K₁ K₂) = (Fintype.card F) ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_commonPlanes_fin_five hK₁ hK₂ hne
  let ePlanes := Fintype.equivFinOfCardEq hPlanes
  let fPlane : ∀ P : commonPlanes K₁ K₂,
      completeBipartiteGraph (linesInPlane K₁ P.1) (linesInPlane K₂ P.1) ≃g
        completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F)) := fun P ↦ by
    have hc₁ : Fintype.card (linesInPlane K₁ P.1) = Fintype.card F := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_linesInPlane_left hK₁ hK₂ hne P.2
    have hc₂ : Fintype.card (linesInPlane K₂ P.1) = Fintype.card F := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_linesInPlane_right hK₁ hK₂ hne P.2
    exact
      { toEquiv := (Fintype.equivFinOfCardEq hc₁).sumCongr (Fintype.equivFinOfCardEq hc₂)
        map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp [completeBipartiteGraph_adj] }
  exact (sigmaGraphCongrIso ePlanes fPlane).comp (lineIntersectionGraphIsoSigma hK₁ hK₂ hne)

end PlanarDecomposition

end Papers.arxiv_2603_24515
