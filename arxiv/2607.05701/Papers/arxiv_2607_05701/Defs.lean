module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Finkel, Jérôme Leroux, "Extending the
   Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic", arXiv:2607.05701,
   https://arxiv.org/abs/2607.05701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PFun
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Extending the Ginsburg–Spanier Theorem to Functions and Mixed Arithmetic

This file introduces the first-order languages, geometric set classes, partial-function classes,
and foundational decomposition lemmas from Sections 2–5 of Finkel and Leroux,
*Extending the Ginsburg--Spanier Theorem to Functions and Mixed Arithmetic* (`arXiv:2607.05701`).

## Main definitions

- First-order languages for the three additive theories:
  `addOrderLang` (`0, 1, +, ≤`), `pureAddOrderLang` (`+, ≤`), `mixedLang` (`0, 1, +, ≤, ∈ ℤ`),
  `pureMixedLang` (`+, ≤, ∈ ℤ`), and `mixedRelLang` (`∈ ℤ`, `≥ 0`, `G_+`).
- Definable sets and partial functions:
  `IsRealAddDefinable`, `IsIntAddDefinable`, `IsMixedDefinable`, `graphSet`,
  `IsRealAddDefinableFun`, `IsIntAddDefinableFun`, `IsMixedDefinableFun`.
- Linear, piecewise-linear, stable, mixed-linear, simple, and piecewise-simple partial functions:
  `IsQLinear`, `IsIntQLinear`, `IsStableByAdd`, `IsFinitePartition`, `IsDefinablePartition`,
  `IsPiecewiseLinear`, `IsIntPiecewiseLinear`, `IsMixedLinear`, `IsPiecewiseMixedLinear`,
  `IsSimpleScalar`, `IsSimple`, `IsPiecewiseSimple` (Definition `def:simple`).
- Polyhedral convex sets (`CmpOp`, `LinConstraint`, `IsPolyhedralConvex`, `removeCoord`) and
  polinear / semi-polinear sets (`IsPolinear`, `IsSemiPolinear`, Definition `def:polinear`).

## Main results

- `vecFract_add_vecFloor` and `unique_fract_floor_decomp`: unique decomposition of `ℝ^n` into
  fractional part in `[0, 1)^n` and integer part in `ℤ^n`.
- `graph_union_iff_dom_union` and `graph_decomposition_equiv`: Lemma `lem:decomp`, the
  bijective correspondence between finite coverings of `G_f` and finite coverings of `dom(f)`.
- `exists_disjoint_partition_of_finite_cover`: refinement of a finite covering into a pairwise
  disjoint finite partition closed under union and set difference.
-/

public section

namespace Papers.arxiv_2607_05701

open FirstOrder FirstOrder.Language Matrix Set

/-! ### Vector Embeddings, Integer Parts, and Fractional Parts -/

/-- Canonical coercion of an integer vector in `ℤ^n` to `ℝ^n`. -/
@[expose] def intVecToReal {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ (z i : ℝ)

/-- Canonical coercion of a rational vector in `ℚ^n` to `ℝ^n`. -/
@[expose] def ratVecToReal {n : ℕ} (q : Fin n → ℚ) : Fin n → ℝ :=
  fun i ↦ (q i : ℝ)

/-- Canonical coercion of an integer vector in `ℤ^n` to `ℚ^n`. -/
@[expose] def intVecToRat {n : ℕ} (z : Fin n → ℤ) : Fin n → ℚ :=
  fun i ↦ (z i : ℚ)

/-- The set `ℚ^n` of rational vectors viewed inside `ℝ^n`. -/
def rationalVecSet (n : ℕ) : Set (Fin n → ℝ) :=
  { x | ∀ i, ∃ q : ℚ, (q : ℝ) = x i }

/-- Component-wise integer part `[x]` of a real vector `x ∈ ℝ^n`. -/
noncomputable def vecFloor {n : ℕ} (x : Fin n → ℝ) : Fin n → ℤ :=
  fun i ↦ ⌊x i⌋

/-- Component-wise fractional part `{x} = x - [x]` of a real vector `x ∈ ℝ^n`. -/
noncomputable def vecFract {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Int.fract (x i)

/-- The half-open unit cube `[0, 1)^n ⊆ ℝ^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  { c | ∀ i, 0 ≤ c i ∧ c i < 1 }

@[simp]
theorem intVecToReal_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVecToReal z i = (z i : ℝ) := rfl

@[simp]
theorem ratVecToReal_apply {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    ratVecToReal q i = (q i : ℝ) := rfl

@[simp]
theorem intVecToRat_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVecToRat z i = (z i : ℚ) := rfl

@[simp]
theorem intVecToReal_zero {n : ℕ} : intVecToReal (0 : Fin n → ℤ) = 0 := by
  ext i; simp

@[simp]
theorem intVecToReal_add {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intVecToReal (z₁ + z₂) = intVecToReal z₁ + intVecToReal z₂ := by
  ext i; simp

@[simp]
theorem intVecToReal_sub {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intVecToReal (z₁ - z₂) = intVecToReal z₁ - intVecToReal z₂ := by
  ext i; simp

@[simp]
theorem intVecToReal_neg {n : ℕ} (z : Fin n → ℤ) :
    intVecToReal (-z) = -intVecToReal z := by
  ext i; simp

theorem intVecToReal_injective {n : ℕ} : Function.Injective (@intVecToReal n) := by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congr_fun h i)

@[simp]
theorem ratVecToReal_zero {n : ℕ} : ratVecToReal (0 : Fin n → ℚ) = 0 := by
  ext i; simp

@[simp]
theorem ratVecToReal_add {n : ℕ} (q₁ q₂ : Fin n → ℚ) :
    ratVecToReal (q₁ + q₂) = ratVecToReal q₁ + ratVecToReal q₂ := by
  ext i; simp

@[simp]
theorem ratVecToReal_sub {n : ℕ} (q₁ q₂ : Fin n → ℚ) :
    ratVecToReal (q₁ - q₂) = ratVecToReal q₁ - ratVecToReal q₂ := by
  ext i; simp

theorem ratVecToReal_injective {n : ℕ} : Function.Injective (@ratVecToReal n) := by
  intro q₁ q₂ h
  ext i
  exact Rat.cast_injective (congr_fun h i)

theorem ratVecToReal_mem_rationalVecSet {n : ℕ} (q : Fin n → ℚ) :
    ratVecToReal q ∈ rationalVecSet n :=
  fun i ↦ ⟨q i, rfl⟩

theorem intVecToReal_mem_rationalVecSet {n : ℕ} (z : Fin n → ℤ) :
    intVecToReal z ∈ rationalVecSet n :=
  fun i ↦ ⟨(z i : ℚ), by simp⟩

theorem mem_rationalVecSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ rationalVecSet n ↔ ∃ q : Fin n → ℚ, ratVecToReal q = x := by
  constructor
  · intro hx
    choose q hq using hx
    exact ⟨q, funext hq⟩
  · rintro ⟨q, rfl⟩
    exact ratVecToReal_mem_rationalVecSet q

@[simp]
theorem vecFloor_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecFloor x i = ⌊x i⌋ := by
  rfl

@[simp]
theorem vecFract_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecFract x i = Int.fract (x i) := by
  rfl

theorem mem_unitCube_iff {n : ℕ} {c : Fin n → ℝ} :
    c ∈ unitCube n ↔ ∀ i, 0 ≤ c i ∧ c i < 1 := Iff.rfl

theorem zero_mem_unitCube (n : ℕ) : (0 : Fin n → ℝ) ∈ unitCube n :=
  fun _ ↦ ⟨le_refl 0, zero_lt_one⟩

theorem vecFract_mem_unitCube {n : ℕ} (x : Fin n → ℝ) : vecFract x ∈ unitCube n :=
  fun i ↦ ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩

/-- Every real vector `x ∈ ℝ^n` is the sum of its fractional part and integer part. -/
theorem vecFract_add_vecFloor {n : ℕ} (x : Fin n → ℝ) :
    vecFract x + intVecToReal (vecFloor x) = x := by
  ext i
  exact Int.fract_add_floor (x i)

/-- Uniqueness of the fractional/integer decomposition `x = c + z` with `c ∈ [0, 1)^n` and
`z ∈ ℤ^n`. -/
theorem unique_fract_floor_decomp {n : ℕ} {c : Fin n → ℝ} {z : Fin n → ℤ}
    (hc : c ∈ unitCube n) :
    vecFract (c + intVecToReal z) = c ∧ vecFloor (c + intVecToReal z) = z := by
  have hfloor : vecFloor (c + intVecToReal z) = z := by
    ext i
    simp only [vecFloor_apply, Pi.add_apply, intVecToReal_apply]
    rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr (hc i), zero_add]
  refine ⟨?_, hfloor⟩
  ext i
  simp only [vecFract_apply, Pi.add_apply, intVecToReal_apply]
  rw [Int.fract_add_intCast, Int.fract_eq_self.mpr (hc i)]

theorem eq_of_unitCube_add_intVecToReal {n : ℕ} {c₁ c₂ : Fin n → ℝ} {z₁ z₂ : Fin n → ℤ}
    (hc₁ : c₁ ∈ unitCube n) (hc₂ : c₂ ∈ unitCube n)
    (h : c₁ + intVecToReal z₁ = c₂ + intVecToReal z₂) :
    c₁ = c₂ ∧ z₁ = z₂ := by
  have h₁ := unique_fract_floor_decomp (z := z₁) hc₁
  have h₂ := unique_fract_floor_decomp (z := z₂) hc₂
  rw [h] at h₁
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

/-- Coercion of a rational matrix `M : Matrix (Fin q) (Fin n) ℚ` to a real matrix. -/
@[expose] def ratMatToReal {q n : ℕ} (M : Matrix (Fin q) (Fin n) ℚ) : Matrix (Fin q) (Fin n) ℝ :=
  M.map ((↑) : ℚ → ℝ)

@[simp]
theorem ratMatToReal_apply {q n : ℕ} (M : Matrix (Fin q) (Fin n) ℚ) (j : Fin q) (i : Fin n) :
    ratMatToReal M j i = (M j i : ℝ) := rfl

theorem ratMatToReal_mulVec_ratVecToReal {q n : ℕ} (M : Matrix (Fin q) (Fin n) ℚ)
    (x : Fin n → ℚ) :
    ratMatToReal M *ᵥ ratVecToReal x = ratVecToReal (M *ᵥ x) := by
  ext j
  simp [Matrix.mulVec, dotProduct]

/-! ### Graphs and Partial Function Decomposition (Section 2.1, Lemma `lem:decomp`) -/

/-- Canonical embedding of the graph `f.graph ⊆ M^n × M^q` into `M^(n + q)`. -/
def graphSet {M : Type*} {n q : ℕ} (f : (Fin n → M) →. (Fin q → M)) :
    Set (Fin (n + q) → M) :=
  { w | (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) }

theorem mem_graphSet_iff {M : Type*} {n q : ℕ} {f : (Fin n → M) →. (Fin q → M)}
    {w : Fin (n + q) → M} :
    w ∈ graphSet f ↔ (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) := Iff.rfl

theorem append_mem_graphSet_iff {M : Type*} {n q : ℕ} {f : (Fin n → M) →. (Fin q → M)}
    {x : Fin n → M} {y : Fin q → M} :
    Fin.append x y ∈ graphSet f ↔ y ∈ f x := by
  simp only [graphSet, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]

theorem append_left_right_eq {M : Type*} {n q : ℕ} (w : Fin (n + q) → M) :
    Fin.append (fun i ↦ w (Fin.castAdd q i)) (fun j ↦ w (Fin.natAdd n j)) = w := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Projection of a subset of `X × Y` onto the first factor `X`. -/
def domOfGraph {X Y : Type*} (G : Set (X × Y)) : Set X :=
  Prod.fst '' G

theorem mem_domOfGraph_iff {X Y : Type*} {G : Set (X × Y)} {x : X} :
    x ∈ domOfGraph G ↔ ∃ y, (x, y) ∈ G := by
  simp [domOfGraph]

/-- **Lemma `lem:decomp` (Section 2.1, `main.tex:202-213`).**
If `G_f = ⋃ i, G i`, then `D i = {x | ∃ y, (x, y) ∈ G i}` satisfies `D i ⊆ dom(f)`,
`dom(f) = ⋃ i, D i`, and each `G i` is the graph of `f|_{D i}`. -/
theorem graph_union_to_dom_union {X Y ι : Type*} (f : X →. Y) (G : ι → Set (X × Y))
    (hG : f.graph = ⋃ i, G i) :
    (∀ i, domOfGraph (G i) ⊆ f.Dom) ∧
    f.Dom = (⋃ i, domOfGraph (G i)) ∧
    ∀ i (hi : domOfGraph (G i) ⊆ f.Dom), G i = (f.restrict hi).graph := by
  have hsub : ∀ i, domOfGraph (G i) ⊆ f.Dom := by
    intro i x hx
    rcases mem_domOfGraph_iff.mp hx with ⟨y, hy⟩
    have hxy : (x, y) ∈ f.graph := hG ▸ Set.mem_iUnion.mpr ⟨i, hy⟩
    exact (PFun.dom_iff_graph f x).mpr ⟨y, hxy⟩
  refine ⟨hsub, ?_, ?_⟩
  · ext x
    simp only [PFun.dom_iff_graph, Set.mem_iUnion, mem_domOfGraph_iff]
    constructor
    · rintro ⟨y, hy⟩
      rw [hG, Set.mem_iUnion] at hy
      rcases hy with ⟨i, hi⟩
      exact ⟨i, y, hi⟩
    · rintro ⟨i, y, hy⟩
      exact ⟨y, hG ▸ Set.mem_iUnion.mpr ⟨i, hy⟩⟩
  · intro i hi
    ext ⟨x, y⟩
    simp only [PFun.graph, Set.mem_ofPred_eq, PFun.mem_restrict, mem_domOfGraph_iff]
    constructor
    · intro hxy
      have hmem : (x, y) ∈ f.graph := hG ▸ Set.mem_iUnion.mpr ⟨i, hxy⟩
      exact ⟨⟨y, hxy⟩, hmem⟩
    · rintro ⟨⟨y', hy'⟩, hfy⟩
      have hfy' : (x, y') ∈ f.graph := hG ▸ Set.mem_iUnion.mpr ⟨i, hy'⟩
      have hy_eq : y = y' := Part.mem_unique hfy hfy'
      simpa [hy_eq] using hy'

/-- Converse of Lemma `lem:decomp`: any covering `dom(f) = ⋃ i, D i` induces a covering
`G_f = ⋃ i, G_{f|_{D i}}`. -/
theorem dom_union_to_graph_union {X Y ι : Type*} (f : X →. Y) (D : ι → Set X)
    (hD : f.Dom = ⋃ i, D i) (hsub : ∀ i, D i ⊆ f.Dom) :
    f.graph = ⋃ i, (f.restrict (hsub i)).graph := by
  ext ⟨x, y⟩
  simp only [PFun.graph, Set.mem_ofPred_eq, Set.mem_iUnion, PFun.mem_restrict]
  constructor
  · intro hxy
    have hx : x ∈ f.Dom := (PFun.mem_dom f x).mpr ⟨y, hxy⟩
    rw [hD, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    exact ⟨i, hi, hxy⟩
  · rintro ⟨_, _, hxy⟩
    exact hxy

/-- **Lemma `lem:decomp` bijective form (Section 2.1, `main.tex:202-213`).**
Finite decompositions `G_f = ⋃ i, G i` are in explicit one-to-one correspondence with finite
decompositions `dom(f) = ⋃ i, D i` via `G i = graph (f|_{D i})`. -/
noncomputable def graph_decomposition_equiv {X Y ι : Type*} (f : X →. Y) :
    { G : ι → Set (X × Y) // f.graph = ⋃ i, G i } ≃
    { D : ι → Set X // f.Dom = ⋃ i, D i } where
  toFun G := ⟨fun i ↦ domOfGraph (G.1 i), (graph_union_to_dom_union f G.1 G.2).2.1⟩
  invFun D :=
    have hsub : ∀ i, D.1 i ⊆ f.Dom := fun i x hx ↦ D.2 ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
    ⟨fun i ↦ (f.restrict (hsub i)).graph, dom_union_to_graph_union f D.1 D.2 hsub⟩
  left_inv G := by
    apply Subtype.ext
    funext i
    exact ((graph_union_to_dom_union f G.1 G.2).2.2 i _).symm
  right_inv D := by
    apply Subtype.ext
    funext i
    have hsub : D.1 i ⊆ f.Dom := fun x hx ↦ D.2 ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
    ext x
    simp only [mem_domOfGraph_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ((PFun.mem_restrict hsub x y).mp hy).1
    · intro hx
      rcases (PFun.mem_dom f x).mp (hsub hx) with ⟨y, hy⟩
      exact ⟨y, (PFun.mem_restrict hsub x y).mpr ⟨hx, hy⟩⟩

/-! ### Finite Partitions and Refinement -/

/-- A finite partition `P` of a set `D`: a finite family of nonempty, pairwise disjoint subsets
whose union is `D`. -/
def IsFinitePartition {α : Type*} (P : Set (Set α)) (D : Set α) : Prop :=
  P.Finite ∧ (∀ X ∈ P, X.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = D

theorem IsFinitePartition.subset_of_mem {α : Type*} {P : Set (Set α)} {D X : Set α}
    (hP : IsFinitePartition P D) (hX : X ∈ P) : X ⊆ D := by
  rw [← hP.2.2.2]
  exact Set.subset_sUnion_of_mem hX

theorem isFinitePartition_iff {α : Type*} {P : Set (Set α)} {D : Set α} :
    IsFinitePartition P D ↔
      P.Finite ∧ (∀ X ∈ P, X.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = D := by rfl

/-- Refining a finite covering `D = ⋃ i : Fin k, A i` into a finite partition `P` whose pieces are
nonempty subsets of the `A i` belonging to any class `Q` closed under union and set difference. -/
theorem exists_disjoint_partition_of_finite_cover {α : Type*} (Q : Set α → Prop)
    (hEmpty : Q ∅)
    (hUnion : ∀ s t, Q s → Q t → Q (s ∪ t))
    (hSdiff : ∀ s t, Q s → Q t → Q (s \ t))
    {k : ℕ} (A : Fin k → Set α) (hA : ∀ i, Q (A i)) :
    ∃ P : Set (Set α), IsFinitePartition P (⋃ i, A i) ∧
      (∀ X ∈ P, Q X) ∧ (∀ X ∈ P, ∃ i, X ⊆ A i) := by
  classical
  let prev : Fin k → Set α := fun i ↦ ⋃ (j : Fin k) (_ : j < i), A j
  let piece : Fin k → Set α := fun i ↦ A i \ prev i
  have hprevP : ∀ i : Fin k, Q (prev i) := by
    intro i
    have : prev i = ⋃ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), A j := by
      ext x; simp [prev]
    rw [this]
    induction (Finset.univ.filter (fun j : Fin k ↦ j < i)) using Finset.induction_on with
    | empty => simpa using hEmpty
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact hUnion _ _ (hA a) ih
  have hpieceP : ∀ i, Q (piece i) := fun i ↦ hSdiff _ _ (hA i) (hprevP i)
  let P : Set (Set α) := { X | ∃ i : Fin k, X = piece i ∧ X.Nonempty }
  refine ⟨P, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Set.finite_range piece).subset (by rintro X ⟨i, rfl, _⟩; exact ⟨i, rfl⟩)
  · rintro X ⟨_, _, hne⟩; exact hne
  · rintro X₁ ⟨i₁, rfl, _⟩ X₂ ⟨i₂, rfl, _⟩ hne
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    rw [Function.onFun, id_eq, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact hx₂.2 (Set.mem_iUnion₂.mpr ⟨i₁, hlt, hx₁.1⟩)
    · exact hx₁.2 (Set.mem_iUnion₂.mpr ⟨i₂, hgt, hx₂.1⟩)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, P, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, ⟨i, rfl, _⟩, hx⟩
      exact ⟨i, hx.1⟩
    · rintro ⟨i, hi⟩
      let S : Finset (Fin k) := Finset.univ.filter (fun j ↦ x ∈ A j)
      have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let m := S.min' hSne
      have hmS : m ∈ S := Finset.min'_mem S hSne
      have hxm : x ∈ A m := (Finset.mem_filter.mp hmS).2
      have hnotprev : x ∉ prev m := by
        simp only [prev, Set.mem_iUnion, not_exists]
        intro j hjm hxj
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
        exact not_lt_of_ge (Finset.min'_le S j hjS) hjm
      exact ⟨piece m, ⟨m, rfl, ⟨x, hxm, hnotprev⟩⟩, ⟨hxm, hnotprev⟩⟩
  · rintro X ⟨i, rfl, _⟩; exact hpieceP i
  · rintro X ⟨i, rfl, _⟩; exact ⟨i, Set.sdiff_subset⟩

/-! ### First-Order Languages for the Three Additive Theories (Sections 2.2 and 5.4) -/

/-- Function symbols for the pure additive language `(+)`, with no constants. -/
inductive PureAddFunc : ℕ → Type
  | add : PureAddFunc 2
  deriving DecidableEq

/-- Relation symbols for the mixed additive language `(≤, ∈ ℤ)`. -/
inductive MixedRel : ℕ → Type
  | le : MixedRel 2
  | isInt : MixedRel 1
  deriving DecidableEq

/-- Relation symbols for the relational mixed language `(∈ ℤ, ≥ 0, G_+)` (Section 5.4). -/
inductive MixedPureRel : ℕ → Type
  | isInt : MixedPureRel 1
  | isNonneg : MixedPureRel 1
  | addGraph : MixedPureRel 3
  deriving DecidableEq

/-- The additive ordered language `(0, 1, +, ≤)`, combining Mathlib's `presburgerFunc` and
`orderRel`. -/
@[expose] def addOrderLang : Language :=
  { Functions := FirstOrder.presburgerFunc
    Relations := Language.orderRel }

/-- The pure additive ordered language `(+, ≤)` without constant symbols. -/
@[expose] def pureAddOrderLang : Language :=
  { Functions := PureAddFunc
    Relations := Language.orderRel }

/-- The mixed additive language `(0, 1, +, ≤, ∈ ℤ)`. -/
@[expose] def mixedLang : Language :=
  { Functions := FirstOrder.presburgerFunc
    Relations := MixedRel }

/-- The pure mixed additive language `(+, ≤, ∈ ℤ)` without constant symbols. -/
@[expose] def pureMixedLang : Language :=
  { Functions := PureAddFunc
    Relations := MixedRel }

/-- The relational mixed additive language `(∈ ℤ, ≥ 0, G_+)` from Section 5.4 (`main.tex:582`). -/
@[expose] def mixedRelLang : Language :=
  { Functions := fun _ ↦ Empty
    Relations := MixedPureRel }

/-- Canonical structure of `addOrderLang` on `ℤ`. -/
instance instAddOrderStructureInt : addOrderLang.Structure ℤ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
  RelMap
    | .le, v => v 0 ≤ v 1

/-- Canonical structure of `addOrderLang` on `ℝ`. -/
instance instAddOrderStructureReal : addOrderLang.Structure ℝ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
  RelMap
    | .le, v => v 0 ≤ v 1

/-- Canonical structure of `pureAddOrderLang` on `ℤ`. -/
instance instPureAddOrderStructureInt : pureAddOrderLang.Structure ℤ where
  funMap
    | .add, v => v 0 + v 1
  RelMap
    | .le, v => v 0 ≤ v 1

/-- Canonical structure of `mixedLang` on `ℝ`, where `isInt x` holds iff `x ∈ ℤ`. -/
instance instMixedStructureReal : mixedLang.Structure ℝ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
  RelMap
    | .le, v => v 0 ≤ v 1
    | .isInt, v => ∃ k : ℤ, (k : ℝ) = v 0

/-- Canonical structure of `pureMixedLang` on `ℝ`. -/
instance instPureMixedStructureReal : pureMixedLang.Structure ℝ where
  funMap
    | .add, v => v 0 + v 1
  RelMap
    | .le, v => v 0 ≤ v 1
    | .isInt, v => ∃ k : ℤ, (k : ℝ) = v 0

/-- Canonical structure of `mixedRelLang` on `ℝ` (`isInt`, `ℝ_{≥ 0}`, and `G_+`). -/
instance instMixedRelStructureReal : mixedRelLang.Structure ℝ where
  funMap f := f.elim
  RelMap
    | .isInt, v => ∃ k : ℤ, (k : ℝ) = v 0
    | .isNonneg, v => 0 ≤ v 0
    | .addGraph, v => v 0 + v 1 = v 2

@[simp] theorem addOrderLang_int_funMap_zero (v : Fin 0 → ℤ) :
    Structure.funMap (L := addOrderLang) (M := ℤ) .zero v = 0 := by rfl

@[simp] theorem addOrderLang_int_funMap_one (v : Fin 0 → ℤ) :
    Structure.funMap (L := addOrderLang) (M := ℤ) .one v = 1 := by rfl

@[simp] theorem addOrderLang_int_funMap_add (v : Fin 2 → ℤ) :
    Structure.funMap (L := addOrderLang) (M := ℤ) .add v = v 0 + v 1 := by rfl

@[simp] theorem addOrderLang_int_relMap_le (v : Fin 2 → ℤ) :
    Structure.RelMap (L := addOrderLang) (M := ℤ) .le v ↔ v 0 ≤ v 1 := by rfl

@[simp] theorem addOrderLang_real_funMap_zero (v : Fin 0 → ℝ) :
    Structure.funMap (L := addOrderLang) (M := ℝ) .zero v = 0 := by rfl

@[simp] theorem addOrderLang_real_funMap_one (v : Fin 0 → ℝ) :
    Structure.funMap (L := addOrderLang) (M := ℝ) .one v = 1 := by rfl

@[simp] theorem addOrderLang_real_funMap_add (v : Fin 2 → ℝ) :
    Structure.funMap (L := addOrderLang) (M := ℝ) .add v = v 0 + v 1 := by rfl

@[simp] theorem addOrderLang_real_relMap_le (v : Fin 2 → ℝ) :
    Structure.RelMap (L := addOrderLang) (M := ℝ) .le v ↔ v 0 ≤ v 1 := by rfl

@[simp] theorem pureAddOrderLang_int_funMap_add (v : Fin 2 → ℤ) :
    Structure.funMap (L := pureAddOrderLang) (M := ℤ) .add v = v 0 + v 1 := by rfl

@[simp] theorem pureAddOrderLang_int_relMap_le (v : Fin 2 → ℤ) :
    Structure.RelMap (L := pureAddOrderLang) (M := ℤ) .le v ↔ v 0 ≤ v 1 := by rfl

@[simp] theorem mixedLang_real_funMap_zero (v : Fin 0 → ℝ) :
    Structure.funMap (L := mixedLang) (M := ℝ) .zero v = 0 := by rfl

@[simp] theorem mixedLang_real_funMap_one (v : Fin 0 → ℝ) :
    Structure.funMap (L := mixedLang) (M := ℝ) .one v = 1 := by rfl

@[simp] theorem mixedLang_real_funMap_add (v : Fin 2 → ℝ) :
    Structure.funMap (L := mixedLang) (M := ℝ) .add v = v 0 + v 1 := by rfl

@[simp] theorem mixedLang_real_relMap_le (v : Fin 2 → ℝ) :
    Structure.RelMap (L := mixedLang) (M := ℝ) .le v ↔ v 0 ≤ v 1 := by rfl

@[simp] theorem mixedLang_real_relMap_isInt (v : Fin 1 → ℝ) :
    Structure.RelMap (L := mixedLang) (M := ℝ) .isInt v ↔ ∃ k : ℤ, (k : ℝ) = v 0 := by rfl

@[simp] theorem pureMixedLang_real_funMap_add (v : Fin 2 → ℝ) :
    Structure.funMap (L := pureMixedLang) (M := ℝ) .add v = v 0 + v 1 := by rfl

@[simp] theorem pureMixedLang_real_relMap_le (v : Fin 2 → ℝ) :
    Structure.RelMap (L := pureMixedLang) (M := ℝ) .le v ↔ v 0 ≤ v 1 := by rfl

@[simp] theorem pureMixedLang_real_relMap_isInt (v : Fin 1 → ℝ) :
    Structure.RelMap (L := pureMixedLang) (M := ℝ) .isInt v ↔ ∃ k : ℤ, (k : ℝ) = v 0 := by rfl

@[simp] theorem mixedRelLang_real_relMap_isInt (v : Fin 1 → ℝ) :
    Structure.RelMap (L := mixedRelLang) (M := ℝ) .isInt v ↔ ∃ k : ℤ, (k : ℝ) = v 0 := by rfl

@[simp] theorem mixedRelLang_real_relMap_isNonneg (v : Fin 1 → ℝ) :
    Structure.RelMap (L := mixedRelLang) (M := ℝ) .isNonneg v ↔ 0 ≤ v 0 := by rfl

@[simp] theorem mixedRelLang_real_relMap_addGraph (v : Fin 3 → ℝ) :
    Structure.RelMap (L := mixedRelLang) (M := ℝ) .addGraph v ↔ v 0 + v 1 = v 2 := by rfl

/-- Term constructors and realization lemmas for `addOrderLang`. -/
@[expose] def addOrderZero {α : Type*} : addOrderLang.Term α :=
  Term.func (L := addOrderLang) (l := 0) (FirstOrder.presburgerFunc.zero : addOrderLang.Functions 0)
    Fin.elim0

/-- Constant `1` term in `addOrderLang`. -/
@[expose] def addOrderOne {α : Type*} : addOrderLang.Term α :=
  Term.func (L := addOrderLang) (l := 0) (FirstOrder.presburgerFunc.one : addOrderLang.Functions 0)
    Fin.elim0

/-- Addition term `t₁ + t₂` in `addOrderLang`. -/
@[expose] def addOrderAdd {α : Type*} (t₁ t₂ : addOrderLang.Term α) : addOrderLang.Term α :=
  Term.func (L := addOrderLang) (l := 2) (FirstOrder.presburgerFunc.add : addOrderLang.Functions 2)
    ![t₁, t₂]

/-- Order atomic formula `t₁ ≤ t₂` in `addOrderLang`. -/
@[expose] def addOrderLe {α : Type*} {m : ℕ}
    (t₁ t₂ : addOrderLang.Term (α ⊕ Fin m)) : addOrderLang.BoundedFormula α m :=
  BoundedFormula.rel (L := addOrderLang) (l := 2)
    (Language.orderRel.le : addOrderLang.Relations 2) ![t₁, t₂]

@[simp] theorem realize_addOrderZero_real {α : Type*} (v : α → ℝ) :
    Term.realize v (addOrderZero : addOrderLang.Term α) = 0 := by rfl

@[simp] theorem realize_addOrderOne_real {α : Type*} (v : α → ℝ) :
    Term.realize v (addOrderOne : addOrderLang.Term α) = 1 := by rfl

@[simp] theorem realize_addOrderAdd_real {α : Type*} (v : α → ℝ) (t₁ t₂ : addOrderLang.Term α) :
    Term.realize v (addOrderAdd t₁ t₂) = Term.realize v t₁ + Term.realize v t₂ := by rfl

@[simp] theorem realize_addOrderLe_real {α : Type*} {m : ℕ} (v : α → ℝ) (xs : Fin m → ℝ)
    (t₁ t₂ : addOrderLang.Term (α ⊕ Fin m)) :
    (addOrderLe t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  rfl

@[simp] theorem realize_addOrderZero_int {α : Type*} (v : α → ℤ) :
    Term.realize v (addOrderZero : addOrderLang.Term α) = 0 := by rfl

@[simp] theorem realize_addOrderOne_int {α : Type*} (v : α → ℤ) :
    Term.realize v (addOrderOne : addOrderLang.Term α) = 1 := by rfl

@[simp] theorem realize_addOrderAdd_int {α : Type*} (v : α → ℤ) (t₁ t₂ : addOrderLang.Term α) :
    Term.realize v (addOrderAdd t₁ t₂) = Term.realize v t₁ + Term.realize v t₂ := by rfl

@[simp] theorem realize_addOrderLe_int {α : Type*} {m : ℕ} (v : α → ℤ) (xs : Fin m → ℤ)
    (t₁ t₂ : addOrderLang.Term (α ⊕ Fin m)) :
    (addOrderLe t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  rfl

@[simp] theorem realize_addOrderFunc_zero_real {α : Type*} (v : α → ℝ)
    (ts : Fin 0 → addOrderLang.Term α) :
    Term.realize v (Term.func (L := addOrderLang) FirstOrder.presburgerFunc.zero ts) = 0 := by rfl

@[simp] theorem realize_addOrderFunc_one_real {α : Type*} (v : α → ℝ)
    (ts : Fin 0 → addOrderLang.Term α) :
    Term.realize v (Term.func (L := addOrderLang) FirstOrder.presburgerFunc.one ts) = 1 := by rfl

@[simp] theorem realize_addOrderFunc_add_real {α : Type*} (v : α → ℝ)
    (ts : Fin 2 → addOrderLang.Term α) :
    Term.realize v (Term.func (L := addOrderLang) FirstOrder.presburgerFunc.add ts) =
      Term.realize v (ts 0) + Term.realize v (ts 1) := by rfl

@[simp] theorem realize_addOrderFunc_zero_int {α : Type*} (v : α → ℤ)
    (ts : Fin 0 → addOrderLang.Term α) :
    Term.realize v (Term.func (L := addOrderLang) FirstOrder.presburgerFunc.zero ts) = 0 := by rfl

@[simp] theorem realize_addOrderFunc_one_int {α : Type*} (v : α → ℤ)
    (ts : Fin 0 → addOrderLang.Term α) :
    Term.realize v (Term.func (L := addOrderLang) FirstOrder.presburgerFunc.one ts) = 1 := by rfl

@[simp] theorem realize_addOrderFunc_add_int {α : Type*} (v : α → ℤ)
    (ts : Fin 2 → addOrderLang.Term α) :
    Term.realize v (Term.func (L := addOrderLang) FirstOrder.presburgerFunc.add ts) =
      Term.realize v (ts 0) + Term.realize v (ts 1) := by rfl

@[simp] theorem realize_addOrderRel_le_real {α : Type*} {m : ℕ} (v : α → ℝ) (xs : Fin m → ℝ)
    (ts : Fin 2 → addOrderLang.Term (α ⊕ Fin m)) :
    (BoundedFormula.rel (L := addOrderLang) Language.orderRel.le ts).Realize v xs ↔
      (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs) := by rfl

@[simp] theorem realize_addOrderRel_le_int {α : Type*} {m : ℕ} (v : α → ℤ) (xs : Fin m → ℤ)
    (ts : Fin 2 → addOrderLang.Term (α ⊕ Fin m)) :
    (BoundedFormula.rel (L := addOrderLang) Language.orderRel.le ts).Realize v xs ↔
      (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs) := by rfl

/-- Constant `0` term in `mixedLang`. -/
@[expose] def mixedZero {α : Type*} : mixedLang.Term α :=
  Term.func (L := mixedLang) (l := 0) (FirstOrder.presburgerFunc.zero : mixedLang.Functions 0)
    Fin.elim0

/-- Constant `1` term in `mixedLang`. -/
@[expose] def mixedOne {α : Type*} : mixedLang.Term α :=
  Term.func (L := mixedLang) (l := 0) (FirstOrder.presburgerFunc.one : mixedLang.Functions 0)
    Fin.elim0

/-- Addition term `t₁ + t₂` in `mixedLang`. -/
@[expose] def mixedAdd {α : Type*} (t₁ t₂ : mixedLang.Term α) : mixedLang.Term α :=
  Term.func (L := mixedLang) (l := 2) (FirstOrder.presburgerFunc.add : mixedLang.Functions 2)
    ![t₁, t₂]

/-- Order atomic formula `t₁ ≤ t₂` in `mixedLang`. -/
@[expose] def mixedLe {α : Type*} {m : ℕ}
    (t₁ t₂ : mixedLang.Term (α ⊕ Fin m)) : mixedLang.BoundedFormula α m :=
  BoundedFormula.rel (L := mixedLang) (l := 2) (MixedRel.le : mixedLang.Relations 2) ![t₁, t₂]

/-- Integrality atomic formula `t ∈ ℤ` in `mixedLang`. -/
@[expose] def mixedIsInt {α : Type*} {m : ℕ}
    (t : mixedLang.Term (α ⊕ Fin m)) : mixedLang.BoundedFormula α m :=
  BoundedFormula.rel (L := mixedLang) (l := 1) (MixedRel.isInt : mixedLang.Relations 1) ![t]

@[simp] theorem realize_mixedZero {α : Type*} (v : α → ℝ) :
    Term.realize v (mixedZero : mixedLang.Term α) = 0 := by rfl

@[simp] theorem realize_mixedOne {α : Type*} (v : α → ℝ) :
    Term.realize v (mixedOne : mixedLang.Term α) = 1 := by rfl

@[simp] theorem realize_mixedAdd {α : Type*} (v : α → ℝ) (t₁ t₂ : mixedLang.Term α) :
    Term.realize v (mixedAdd t₁ t₂) = Term.realize v t₁ + Term.realize v t₂ := by rfl

@[simp] theorem realize_mixedLe {α : Type*} {m : ℕ} (v : α → ℝ) (xs : Fin m → ℝ)
    (t₁ t₂ : mixedLang.Term (α ⊕ Fin m)) :
    (mixedLe t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  rfl

@[simp] theorem realize_mixedIsInt {α : Type*} {m : ℕ} (v : α → ℝ) (xs : Fin m → ℝ)
    (t : mixedLang.Term (α ⊕ Fin m)) :
    (mixedIsInt t).Realize v xs ↔ ∃ k : ℤ, (k : ℝ) = t.realize (Sum.elim v xs) := by
  rfl

/-- A subset of `ℝ^n` is definable in the real additive theory `FO(ℝ, +, ≤)` (with standard
constants `0, 1`, equivalently rational parameters). -/
def IsRealAddDefinable {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  (∅ : Set ℝ).Definable addOrderLang S

/-- A subset of `ℤ^n` is definable in Presburger arithmetic `FO(ℤ, +, ≤)`. -/
def IsIntAddDefinable {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  (∅ : Set ℤ).Definable addOrderLang S

/-- A subset of `ℝ^n` is mixed-linear, i.e., definable in the mixed additive theory
`FO(ℝ, ℤ, +, ≤)`. -/
def IsMixedDefinable {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  (∅ : Set ℝ).Definable mixedLang S

/-- A partial function `f : ℝ^n →. ℝ^q` is definable in `FO(ℝ, +, ≤)` iff its graph is. -/
def IsRealAddDefinableFun {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  IsRealAddDefinable (graphSet f)

/-- A partial function `f : ℤ^n →. ℤ^q` is definable in `FO(ℤ, +, ≤)` iff its graph is. -/
def IsIntAddDefinableFun {n q : ℕ} (f : (Fin n → ℤ) →. (Fin q → ℤ)) : Prop :=
  IsIntAddDefinable (graphSet f)

/-- A partial function `f : ℝ^n →. ℝ^q` is definable in `FO(ℝ, ℤ, +, ≤)` iff its graph is. -/
def IsMixedDefinableFun {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  IsMixedDefinable (graphSet f)

/-- A finite partition `P` of `D ⊆ M^n` is definable in a first-order language `L` iff every
piece `X ∈ P` is `∅`-definable in `L`. -/
def IsDefinablePartition (L : Language) {M : Type*} [L.Structure M] {n : ℕ}
    (P : Set (Set (Fin n → M))) (D : Set (Fin n → M)) : Prop :=
  IsFinitePartition P D ∧ ∀ X ∈ P, (∅ : Set M).Definable L X

theorem IsDefinablePartition.isFinitePartition {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {P : Set (Set (Fin n → M))} {D : Set (Fin n → M)} (hP : IsDefinablePartition L P D) :
    IsFinitePartition P D := hP.1

theorem IsDefinablePartition.subset_of_mem {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {P : Set (Set (Fin n → M))} {D X : Set (Fin n → M)} (hP : IsDefinablePartition L P D)
    (hX : X ∈ P) : X ⊆ D :=
  hP.isFinitePartition.subset_of_mem hX

/-! ### Linear, Piecewise-Linear, and Stable Functions (Section 2.3) -/

/-- A partial function `f : ℝ^n →. ℝ^q` is `ℚ`-linear (affine with rational coefficients) iff
there exist `M ∈ ℚ^(q × n)` and `v ∈ ℚ^q` with `f(a) = M a + v` on `dom(f)`. -/
def IsQLinear {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  ∃ (M : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
    ∀ a ∈ f.Dom, ratMatToReal M *ᵥ a + ratVecToReal v ∈ f a

/-- A partial function `f : ℤ^n →. ℤ^q` is `ℚ`-linear iff there exist `M ∈ ℚ^(q × n)` and
`v ∈ ℚ^q` with `(f(a) : ℝ^q) = M (a : ℝ^n) + v` on `dom(f)`. -/
def IsIntQLinear {n q : ℕ} (f : (Fin n → ℤ) →. (Fin q → ℤ)) : Prop :=
  ∃ (M : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
    ∀ a y, y ∈ f a → intVecToRat y = M *ᵥ intVecToRat a + v

/-- A partial function `f : ℝ^n →. ℝ^q` is `L`-piecewise `ℚ`-linear iff `dom(f)` admits a finite
`L`-definable partition on every piece of which `f` is `ℚ`-linear. -/
def IsPiecewiseLinear (L : Language) [L.Structure ℝ] {n q : ℕ}
    (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  ∃ P : Set (Set (Fin n → ℝ)), ∃ hP : IsDefinablePartition L P f.Dom,
    ∀ X (hX : X ∈ P), IsQLinear (f.restrict (hP.1.subset_of_mem hX))

/-- A partial function `f : ℤ^n →. ℤ^q` is `L`-piecewise `ℚ`-linear iff `dom(f)` admits a finite
`L`-definable partition on every piece of which `f` is `ℚ`-linear. -/
def IsIntPiecewiseLinear (L : Language) [L.Structure ℤ] {n q : ℕ}
    (f : (Fin n → ℤ) →. (Fin q → ℤ)) : Prop :=
  ∃ P : Set (Set (Fin n → ℤ)), ∃ hP : IsDefinablePartition L P f.Dom,
    ∀ X (hX : X ∈ P), IsIntQLinear (f.restrict (hP.1.subset_of_mem hX))

/-- A partial function `f : ℝ^n →. ℝ^q` is stable by addition iff for all `a₁, a₂ ∈ dom(f)`,
`a₁ + a₂ ∈ dom(f)` and `f(a₁ + a₂) = f(a₁) + f(a₂)`. -/
def IsStableByAdd {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  ∀ a₁ y₁ a₂ y₂, y₁ ∈ f a₁ → y₂ ∈ f a₂ → y₁ + y₂ ∈ f (a₁ + a₂)

/-! ### Polyhedral Convex Sets (Section 3.1) -/

/-- Comparison operator `# ∈ {<, ≤, =, ≥, >}` for a rational linear constraint. -/
inductive CmpOp : Type
  | lt : CmpOp
  | le : CmpOp
  | eq : CmpOp
  | ge : CmpOp
  | gt : CmpOp
  deriving DecidableEq

/-- Evaluation of a comparison operator on two elements of a linear order. -/
def CmpOp.eval {α : Type*} [LinearOrder α] : CmpOp → α → α → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .eq, a, b => a = b
  | .ge, a, b => b ≤ a
  | .gt, a, b => b < a

@[simp] theorem CmpOp.eval_lt {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.lt.eval a b ↔ a < b := Iff.rfl

@[simp] theorem CmpOp.eval_le {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.le.eval a b ↔ a ≤ b := Iff.rfl

@[simp] theorem CmpOp.eval_eq {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.eq.eval a b ↔ a = b := Iff.rfl

@[simp] theorem CmpOp.eval_ge {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.ge.eval a b ↔ b ≤ a := Iff.rfl

@[simp] theorem CmpOp.eval_gt {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.gt.eval a b ↔ b < a := Iff.rfl

/-- A single rational linear constraint `∑ i, α i * c i # β` in `ℝ^n`. -/
@[ext] structure LinConstraint (n : ℕ) where
  /-- Rational coefficient vector `α ∈ ℚ^n`. -/
  coeffs : Fin n → ℚ
  /-- Comparison operator `# ∈ {<, ≤, =, ≥, >}`. -/
  op : CmpOp
  /-- Rational right-hand side `β ∈ ℚ`. -/
  rhs : ℚ

/-- Satisfaction of a rational linear constraint by a vector `c ∈ ℝ^n`. -/
def LinConstraint.holds {n : ℕ} (lc : LinConstraint n) (c : Fin n → ℝ) : Prop :=
  lc.op.eval (∑ i : Fin n, (lc.coeffs i : ℝ) * c i) (lc.rhs : ℝ)

/-- Solution set of a finite list of rational linear constraints. -/
def polyhedralSolutionSet {n : ℕ} (cs : List (LinConstraint n)) : Set (Fin n → ℝ) :=
  { c | ∀ lc ∈ cs, lc.holds c }

/-- A `ℚ`-polyhedral convex set of `ℝ^n` (Section 3.1, `main.tex:309-316`): the solution set of
a finite (possibly empty) system of rational linear constraints. -/
def IsPolyhedralConvex {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∃ cs : List (LinConstraint n), C = polyhedralSolutionSet cs

/-- The `i`-th component removal `∃_i S ⊆ ℝ^n` of a set `S ⊆ ℝ^(n+1)` (Sections 3.1 and 5.3). -/
def removeCoord {n : ℕ} (i : Fin (n + 1)) (S : Set (Fin (n + 1) → ℝ)) : Set (Fin n → ℝ) :=
  { c | ∃ r : ℝ, Fin.insertNth i r c ∈ S }

theorem mem_removeCoord_iff {n : ℕ} {i : Fin (n + 1)} {S : Set (Fin (n + 1) → ℝ)}
    {c : Fin n → ℝ} :
    c ∈ removeCoord i S ↔ ∃ r : ℝ, Fin.insertNth i r c ∈ S := Iff.rfl

/-! ### Polinear and Semi-Polinear Sets (Section 5.2, Definition `def:polinear`) -/

/-- **Definition `def:polinear` (Section 5.2, `main.tex:493-502`).**
A subset `L ⊆ ℝ^n` is *polinear* iff `L = C + b + M` where `C ⊆ [0, 1)^n` is a nonempty
`ℚ`-polyhedral convex set, `b ∈ ℤ^n`, and `M ⊆ ℤ^n` is a finitely generated additive submonoid. -/
def IsPolinear {n : ℕ} (L : Set (Fin n → ℝ)) : Prop :=
  ∃ (C : Set (Fin n → ℝ)) (b : Fin n → ℤ) (M : AddSubmonoid (Fin n → ℤ)),
    IsPolyhedralConvex C ∧ C ⊆ unitCube n ∧ C.Nonempty ∧ M.FG ∧
    L = { s | ∃ c ∈ C, ∃ m ∈ M, s = c + intVecToReal (b + m) }

/-- **Definition `def:polinear` (Section 5.2, `main.tex:501`).**
A subset `S ⊆ ℝ^n` is *semi-polinear* iff it is a finite union of polinear sets. -/
def IsSemiPolinear {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ Lset : Set (Set (Fin n → ℝ)), Lset.Finite ∧ (∀ L ∈ Lset, IsPolinear L) ∧ S = ⋃₀ Lset

/-! ### Mixed-Linear, Simple, and Piecewise-Simple Functions (Section 5.5) -/

/-- A partial function `f : ℝ^n →. ℝ^q` is *mixed-linear* (Section 5.5, `main.tex:669-671`) iff
there exist `M, N ∈ ℚ^(q × n)` and `v ∈ ℚ^q` such that `f(a) = M a + N [a] + v` on `dom(f)`. -/
def IsMixedLinear {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  ∃ (M N : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
    ∀ a ∈ f.Dom,
      ratMatToReal M *ᵥ a + ratMatToReal N *ᵥ intVecToReal (vecFloor a) + ratVecToReal v ∈ f a

/-- A partial function `f : ℝ^n →. ℝ^q` is `FO(ℝ, ℤ, +, ≤)`-piecewise mixed-linear iff `dom(f)`
admits a finite `FO(ℝ, ℤ, +, ≤)`-definable partition on each piece of which `f` is mixed-linear. -/
def IsPiecewiseMixedLinear {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  ∃ P : Set (Set (Fin n → ℝ)), ∃ hP : IsDefinablePartition mixedLang P f.Dom,
    ∀ X (hX : X ∈ P), IsMixedLinear (f.restrict (hP.1.subset_of_mem hX))

/-- **Definition `def:simple` (scalar form, Section 5.5, `main.tex:673-680`).**
A partial function `f : ℝ^n →. ℝ` is *simple* iff `dom(f)` is semi-polinear and there exist
`α ∈ ℚ` and `a, b ∈ ℚ^n` with `f(c + z) = α + ∑ i, (a i * c i + b i * z i)` for all `c ∈ [0, 1)^n`
and `z ∈ ℤ^n` with `c + z ∈ dom(f)`. -/
def IsSimpleScalar {n : ℕ} (f : (Fin n → ℝ) →. ℝ) : Prop :=
  IsSemiPolinear f.Dom ∧
  ∃ (α : ℚ) (a b : Fin n → ℚ),
    ∀ (c : Fin n → ℝ) (z : Fin n → ℤ),
      c ∈ unitCube n → c + intVecToReal z ∈ f.Dom →
      (α : ℝ) + (∑ i : Fin n, ((a i : ℝ) * c i + (b i : ℝ) * (z i : ℝ))) ∈
        f (c + intVecToReal z)

/-- **Definition `def:simple` (vector form, Section 5.5, `main.tex:673-683, 786-790`).**
A partial function `f : ℝ^n →. ℝ^q` is *simple* iff `dom(f)` is semi-polinear and there exist
`α ∈ ℚ^q` and `A, B ∈ ℚ^(q × n)` such that `f(c + z) = α + A c + B z` for all `c ∈ [0, 1)^n`
and `z ∈ ℤ^n` with `c + z ∈ dom(f)`. -/
def IsSimple {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  IsSemiPolinear f.Dom ∧
  ∃ (α : Fin q → ℚ) (A B : Matrix (Fin q) (Fin n) ℚ),
    ∀ (c : Fin n → ℝ) (z : Fin n → ℤ),
      c ∈ unitCube n → c + intVecToReal z ∈ f.Dom →
      ratVecToReal α + ratMatToReal A *ᵥ c + ratMatToReal B *ᵥ intVecToReal z ∈
        f (c + intVecToReal z)

/-- **Definition `def:simple` (Section 5.5, `main.tex:681-683`).**
A partial function `f : ℝ^n →. ℝ^q` is *piecewise-simple* iff `dom(f)` admits a finite partition
into semi-polinear sets on each of which `f` is simple. -/
def IsPiecewiseSimple {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) : Prop :=
  ∃ P : Set (Set (Fin n → ℝ)), ∃ hP : IsFinitePartition P f.Dom,
    ∀ X (hX : X ∈ P), IsSimple (f.restrict (hP.subset_of_mem hX))

/-! ### Semantic Characterizations of Restricted Function Predicates -/

theorem isQLinear_restrict_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} {X : Set (Fin n → ℝ)}
    (hX : X ⊆ f.Dom) :
    IsQLinear (f.restrict hX) ↔
      ∃ (M : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
        ∀ a ∈ X, ratMatToReal M *ᵥ a + ratVecToReal v ∈ f a := by
  simp only [IsQLinear, PFun.dom_restrict, PFun.mem_restrict]
  constructor
  · rintro ⟨M, v, h⟩
    exact ⟨M, v, fun a ha ↦ (h a ha).2⟩
  · rintro ⟨M, v, h⟩
    exact ⟨M, v, fun a ha ↦ ⟨ha, h a ha⟩⟩

theorem isIntQLinear_restrict_iff {n q : ℕ} {f : (Fin n → ℤ) →. (Fin q → ℤ)} {X : Set (Fin n → ℤ)}
    (hX : X ⊆ f.Dom) :
    IsIntQLinear (f.restrict hX) ↔
      ∃ (M : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
        ∀ a ∈ X, ∀ y, y ∈ f a → intVecToRat y = M *ᵥ intVecToRat a + v := by
  simp only [IsIntQLinear, PFun.mem_restrict]
  constructor
  · rintro ⟨M, v, h⟩
    exact ⟨M, v, fun a ha y hy ↦ h a y ⟨ha, hy⟩⟩
  · rintro ⟨M, v, h⟩
    exact ⟨M, v, fun a y ⟨ha, hy⟩ ↦ h a ha y hy⟩

theorem isMixedLinear_restrict_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} {X : Set (Fin n → ℝ)}
    (hX : X ⊆ f.Dom) :
    IsMixedLinear (f.restrict hX) ↔
      ∃ (M N : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
        ∀ a ∈ X,
          ratMatToReal M *ᵥ a + ratMatToReal N *ᵥ intVecToReal (vecFloor a) + ratVecToReal v ∈
            f a := by
  simp only [IsMixedLinear, PFun.dom_restrict, PFun.mem_restrict]
  constructor
  · rintro ⟨M, N, v, h⟩
    exact ⟨M, N, v, fun a ha ↦ (h a ha).2⟩
  · rintro ⟨M, N, v, h⟩
    exact ⟨M, N, v, fun a ha ↦ ⟨ha, h a ha⟩⟩

theorem isSimple_restrict_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} {X : Set (Fin n → ℝ)}
    (hX : X ⊆ f.Dom) :
    IsSimple (f.restrict hX) ↔
      IsSemiPolinear X ∧
      ∃ (α : Fin q → ℚ) (A B : Matrix (Fin q) (Fin n) ℚ),
        ∀ (c : Fin n → ℝ) (z : Fin n → ℤ),
          c ∈ unitCube n → c + intVecToReal z ∈ X →
          ratVecToReal α + ratMatToReal A *ᵥ c + ratMatToReal B *ᵥ intVecToReal z ∈
            f (c + intVecToReal z) := by
  simp only [IsSimple, PFun.dom_restrict, PFun.mem_restrict]
  constructor
  · rintro ⟨hsp, α, A, B, h⟩
    exact ⟨hsp, α, A, B, fun c z hc hcz ↦ (h c z hc hcz).2⟩
  · rintro ⟨hsp, α, A, B, h⟩
    exact ⟨hsp, α, A, B, fun c z hc hcz ↦ ⟨hcz, h c z hc hcz⟩⟩

/-- Scalar `IsSimpleScalar` agrees with 1-dimensional vector `IsSimple`. -/
theorem isSimpleScalar_iff_isSimple {n : ℕ} (f : (Fin n → ℝ) →. ℝ) :
    IsSimpleScalar f ↔ IsSimple (f.map (fun y (_ : Fin 1) ↦ y)) := by
  constructor
  · rintro ⟨hdom, α, a, b, h⟩
    refine ⟨by simpa [PFun.dom_map] using hdom, fun _ ↦ α, Matrix.of fun _ i ↦ a i,
      Matrix.of fun _ i ↦ b i, fun c z hc hcz ↦ ?_⟩
    rw [PFun.dom_map] at hcz
    rw [PFun.mem_map]
    refine ⟨(α : ℝ) + ∑ i : Fin n, ((a i : ℝ) * c i + (b i : ℝ) * (z i : ℝ)),
      h c z hc hcz, ?_⟩
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_assoc]
  · rintro ⟨hdom, α, A, B, h⟩
    refine ⟨by simpa [PFun.dom_map] using hdom, α 0, fun i ↦ A 0 i, fun i ↦ B 0 i,
      fun c z hc hcz ↦ ?_⟩
    have hmem := h c z hc (by simpa [PFun.dom_map] using hcz)
    rw [PFun.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hval := congr_fun heq 0
    have hy_eq :
        y = (α 0 : ℝ) + ∑ i : Fin n, ((A 0 i : ℝ) * c i + (B 0 i : ℝ) * (z i : ℝ)) := by
      simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_assoc] using hval
    rwa [← hy_eq]

/-! ### Characterization Lemmas for Downstream Modules -/

theorem isRealAddDefinable_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsRealAddDefinable S ↔ (∅ : Set ℝ).Definable addOrderLang S := by rfl

theorem IsRealAddDefinable.empty (n : ℕ) : IsRealAddDefinable (∅ : Set (Fin n → ℝ)) :=
  Set.definable_empty

theorem IsRealAddDefinable.univ (n : ℕ) : IsRealAddDefinable (Set.univ : Set (Fin n → ℝ)) :=
  Set.definable_univ

theorem IsRealAddDefinable.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsRealAddDefinable S₁) (h₂ : IsRealAddDefinable S₂) : IsRealAddDefinable (S₁ ∩ S₂) :=
  Set.Definable.inter h₁ h₂

theorem IsRealAddDefinable.union {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsRealAddDefinable S₁) (h₂ : IsRealAddDefinable S₂) : IsRealAddDefinable (S₁ ∪ S₂) :=
  Set.Definable.union h₁ h₂

theorem IsRealAddDefinable.sdiff {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsRealAddDefinable S₁) (h₂ : IsRealAddDefinable S₂) : IsRealAddDefinable (S₁ \ S₂) :=
  Set.Definable.sdiff h₁ h₂

theorem IsRealAddDefinable.compl {n : ℕ} {S : Set (Fin n → ℝ)}
    (h : IsRealAddDefinable S) : IsRealAddDefinable Sᶜ :=
  Set.Definable.compl h

theorem isIntAddDefinable_iff {n : ℕ} {S : Set (Fin n → ℤ)} :
    IsIntAddDefinable S ↔ (∅ : Set ℤ).Definable addOrderLang S := by rfl

theorem IsIntAddDefinable.empty (n : ℕ) : IsIntAddDefinable (∅ : Set (Fin n → ℤ)) :=
  Set.definable_empty

theorem IsIntAddDefinable.univ (n : ℕ) : IsIntAddDefinable (Set.univ : Set (Fin n → ℤ)) :=
  Set.definable_univ

theorem IsIntAddDefinable.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℤ)}
    (h₁ : IsIntAddDefinable S₁) (h₂ : IsIntAddDefinable S₂) : IsIntAddDefinable (S₁ ∩ S₂) :=
  Set.Definable.inter h₁ h₂

theorem IsIntAddDefinable.union {n : ℕ} {S₁ S₂ : Set (Fin n → ℤ)}
    (h₁ : IsIntAddDefinable S₁) (h₂ : IsIntAddDefinable S₂) : IsIntAddDefinable (S₁ ∪ S₂) :=
  Set.Definable.union h₁ h₂

theorem IsIntAddDefinable.sdiff {n : ℕ} {S₁ S₂ : Set (Fin n → ℤ)}
    (h₁ : IsIntAddDefinable S₁) (h₂ : IsIntAddDefinable S₂) : IsIntAddDefinable (S₁ \ S₂) :=
  Set.Definable.sdiff h₁ h₂

theorem IsIntAddDefinable.compl {n : ℕ} {S : Set (Fin n → ℤ)}
    (h : IsIntAddDefinable S) : IsIntAddDefinable Sᶜ :=
  Set.Definable.compl h

theorem isMixedDefinable_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsMixedDefinable S ↔ (∅ : Set ℝ).Definable mixedLang S := by rfl

theorem IsMixedDefinable.empty (n : ℕ) : IsMixedDefinable (∅ : Set (Fin n → ℝ)) :=
  Set.definable_empty

theorem IsMixedDefinable.univ (n : ℕ) : IsMixedDefinable (Set.univ : Set (Fin n → ℝ)) :=
  Set.definable_univ

theorem IsMixedDefinable.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsMixedDefinable S₁) (h₂ : IsMixedDefinable S₂) : IsMixedDefinable (S₁ ∩ S₂) :=
  Set.Definable.inter h₁ h₂

theorem IsMixedDefinable.union {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsMixedDefinable S₁) (h₂ : IsMixedDefinable S₂) : IsMixedDefinable (S₁ ∪ S₂) :=
  Set.Definable.union h₁ h₂

theorem IsMixedDefinable.sdiff {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsMixedDefinable S₁) (h₂ : IsMixedDefinable S₂) : IsMixedDefinable (S₁ \ S₂) :=
  Set.Definable.sdiff h₁ h₂

theorem IsMixedDefinable.compl {n : ℕ} {S : Set (Fin n → ℝ)}
    (h : IsMixedDefinable S) : IsMixedDefinable Sᶜ :=
  Set.Definable.compl h

theorem isRealAddDefinableFun_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsRealAddDefinableFun f ↔ IsRealAddDefinable (graphSet f) := by rfl

theorem isIntAddDefinableFun_iff {n q : ℕ} {f : (Fin n → ℤ) →. (Fin q → ℤ)} :
    IsIntAddDefinableFun f ↔ IsIntAddDefinable (graphSet f) := by rfl

theorem isMixedDefinableFun_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsMixedDefinableFun f ↔ IsMixedDefinable (graphSet f) := by rfl

theorem isDefinablePartition_iff {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {P : Set (Set (Fin n → M))} {D : Set (Fin n → M)} :
    IsDefinablePartition L P D ↔
      IsFinitePartition P D ∧ ∀ X ∈ P, (∅ : Set M).Definable L X := by rfl

theorem isQLinear_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsQLinear f ↔ ∃ (M : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
      ∀ a ∈ f.Dom, ratMatToReal M *ᵥ a + ratVecToReal v ∈ f a := by rfl

theorem isIntQLinear_iff {n q : ℕ} {f : (Fin n → ℤ) →. (Fin q → ℤ)} :
    IsIntQLinear f ↔ ∃ (M : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
      ∀ a y, y ∈ f a → intVecToRat y = M *ᵥ intVecToRat a + v := by rfl

theorem isPiecewiseLinear_iff {L : Language} [L.Structure ℝ] {n q : ℕ}
    {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsPiecewiseLinear L f ↔
      ∃ P : Set (Set (Fin n → ℝ)), ∃ hP : IsDefinablePartition L P f.Dom,
        ∀ X (hX : X ∈ P), IsQLinear (f.restrict (hP.subset_of_mem hX)) := by rfl

theorem isIntPiecewiseLinear_iff {L : Language} [L.Structure ℤ] {n q : ℕ}
    {f : (Fin n → ℤ) →. (Fin q → ℤ)} :
    IsIntPiecewiseLinear L f ↔
      ∃ P : Set (Set (Fin n → ℤ)), ∃ hP : IsDefinablePartition L P f.Dom,
        ∀ X (hX : X ∈ P), IsIntQLinear (f.restrict (hP.subset_of_mem hX)) := by rfl

theorem isStableByAdd_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsStableByAdd f ↔ ∀ a₁ y₁ a₂ y₂, y₁ ∈ f a₁ → y₂ ∈ f a₂ → y₁ + y₂ ∈ f (a₁ + a₂) := by rfl

theorem LinConstraint.holds_iff {n : ℕ} {lc : LinConstraint n} {c : Fin n → ℝ} :
    lc.holds c ↔ lc.op.eval (∑ i : Fin n, (lc.coeffs i : ℝ) * c i) (lc.rhs : ℝ) := by rfl

theorem mem_polyhedralSolutionSet_iff {n : ℕ} {cs : List (LinConstraint n)} {c : Fin n → ℝ} :
    c ∈ polyhedralSolutionSet cs ↔ ∀ lc ∈ cs, lc.holds c := by rfl

theorem isPolyhedralConvex_iff {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsPolyhedralConvex C ↔ ∃ cs : List (LinConstraint n), C = polyhedralSolutionSet cs := by rfl

theorem isPolinear_iff {n : ℕ} {L : Set (Fin n → ℝ)} :
    IsPolinear L ↔
      ∃ (C : Set (Fin n → ℝ)) (b : Fin n → ℤ) (M : AddSubmonoid (Fin n → ℤ)),
        IsPolyhedralConvex C ∧ C ⊆ unitCube n ∧ C.Nonempty ∧ M.FG ∧
        L = { s | ∃ c ∈ C, ∃ m ∈ M, s = c + intVecToReal (b + m) } := by rfl

theorem isSemiPolinear_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsSemiPolinear S ↔
      ∃ Lset : Set (Set (Fin n → ℝ)), Lset.Finite ∧ (∀ L ∈ Lset, IsPolinear L) ∧ S = ⋃₀ Lset := by
  rfl

theorem isMixedLinear_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsMixedLinear f ↔
      ∃ (M N : Matrix (Fin q) (Fin n) ℚ) (v : Fin q → ℚ),
        ∀ a ∈ f.Dom,
          ratMatToReal M *ᵥ a + ratMatToReal N *ᵥ intVecToReal (vecFloor a) + ratVecToReal v ∈
            f a := by rfl

theorem isPiecewiseMixedLinear_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsPiecewiseMixedLinear f ↔
      ∃ P : Set (Set (Fin n → ℝ)), ∃ hP : IsDefinablePartition mixedLang P f.Dom,
        ∀ X (hX : X ∈ P), IsMixedLinear (f.restrict (hP.subset_of_mem hX)) := by rfl

theorem isSimpleScalar_iff {n : ℕ} {f : (Fin n → ℝ) →. ℝ} :
    IsSimpleScalar f ↔
      IsSemiPolinear f.Dom ∧
      ∃ (α : ℚ) (a b : Fin n → ℚ),
        ∀ (c : Fin n → ℝ) (z : Fin n → ℤ),
          c ∈ unitCube n → c + intVecToReal z ∈ f.Dom →
          (α : ℝ) + (∑ i : Fin n, ((a i : ℝ) * c i + (b i : ℝ) * (z i : ℝ))) ∈
            f (c + intVecToReal z) := by rfl

theorem isSimple_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsSimple f ↔
      IsSemiPolinear f.Dom ∧
      ∃ (α : Fin q → ℚ) (A B : Matrix (Fin q) (Fin n) ℚ),
        ∀ (c : Fin n → ℝ) (z : Fin n → ℤ),
          c ∈ unitCube n → c + intVecToReal z ∈ f.Dom →
          ratVecToReal α + ratMatToReal A *ᵥ c + ratMatToReal B *ᵥ intVecToReal z ∈
            f (c + intVecToReal z) := by rfl

theorem isPiecewiseSimple_iff {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} :
    IsPiecewiseSimple f ↔
      ∃ P : Set (Set (Fin n → ℝ)), ∃ hP : IsFinitePartition P f.Dom,
        ∀ X (hX : X ∈ P), IsSimple (f.restrict (hP.subset_of_mem hX)) := by rfl

end Papers.arxiv_2607_05701
