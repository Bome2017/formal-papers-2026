module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Fujishige, Ryuhei Mizutani, "A Note
   on Ordinal Submodularity", arXiv:2602.16203 (v1), https://arxiv.org/abs/2602.16203. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.BooleanAlgebra.Basic
public import TauCeti.Order.Lattice.Submodular

/-!
# Ordinal Notions of Submodularity

This module formalizes Sections 1 and 2 of Satoru Fujishige and Ryuhei Mizutani,
*A Note on Ordinal Submodularity* (`arXiv:2602.16203v1`), under standard Lean axioms.

The predicates `IsQ1Submodular`, `IsQ2Submodular`, `IsQ3Submodular`, `IsQ4Submodular`,
`IsQuasisubmodular`, and `IsWeaklyQuasisubmodular` are formulated for arbitrary functions
`f : L → P` on a lattice `L`, automatically covering finite Boolean lattices `Finset E` and
integer vector lattices `E → ℤ`, together with lattice homomorphisms, order isomorphisms, order
embeddings, and strictly monotone codomain transformations.

## Main declarations

- `Papers.«arxiv-2602.16203».IsQ1Submodular`, `Papers.«arxiv-2602.16203».IsQ2Submodular`,
  `Papers.«arxiv-2602.16203».IsQ3Submodular`, `Papers.«arxiv-2602.16203».IsQ4Submodular`,
  `Papers.«arxiv-2602.16203».IsQuasisubmodular`,
  `Papers.«arxiv-2602.16203».IsWeaklyQuasisubmodular`: ordinal submodularity classes and
  unfolding APIs.
- `Papers.«arxiv-2602.16203».isQ1Submodular_finset_iff`–`isQuasisubmodular_finset_iff`,
  `Papers.«arxiv-2602.16203».pi_sup_apply`, `Papers.«arxiv-2602.16203».pi_inf_apply`,
  `Papers.«arxiv-2602.16203».indicatorLatticeHom`: specializations to `Finset E` and `E → ℤ`,
  plus invariance along lattice homomorphisms, order embeddings, and strictly monotone maps.
- `Papers.«arxiv-2602.16203».isQ1Submodular_iff_lt_or_le`,
  `Papers.«arxiv-2602.16203».isQ2Submodular_iff_le_or_lt`,
  `Papers.«arxiv-2602.16203».isQ3Submodular_iff_le_or_le`,
  `Papers.«arxiv-2602.16203».isQ3Submodular_iff_inf_le_or_sup_le`,
  `Papers.«arxiv-2602.16203».isQ3Submodular_iff_symm_min_max`: disjunctive and symmetric forms.
- `Papers.«arxiv-2602.16203».IsQ1Supermodular`–`IsQuasisupermodular`,
  `Papers.«arxiv-2602.16203».isQ1Submodular_toDual_iff`–`isQuasisubmodular_toDual_iff`,
  `Papers.«arxiv-2602.16203».isQ3Submodular_orderDual_iff`,
  `Papers.«arxiv-2602.16203».isQ4Submodular_orderDual_iff`,
  `Papers.«arxiv-2602.16203».isQ2Submodular_iff_isQ1Submodular_orderDual`,
  `Papers.«arxiv-2602.16203».isQuasisubmodular_orderDual_iff`,
  `Papers.«arxiv-2602.16203».isQ3Submodular_compl_iff`–`isQuasisubmodular_compl_iff`: codomain
  order-duality and domain lattice duality.
- `Papers.«arxiv-2602.16203».isSubmodular_orderDual_iff`,
  `Papers.«arxiv-2602.16203».isSubmodular_compl_iff`,
  `Papers.«arxiv-2602.16203».IsQuasisubmodular.of_isSubmodular`: bridge from `TauCeti.IsSubmodular`.
- `Papers.«arxiv-2602.16203».isQ3Submodular_iff_forall_q1_or_q2`,
  `Papers.«arxiv-2602.16203».IsQ3Submodular.isQ4Submodular`,
  `Papers.«arxiv-2602.16203».strictQ4WitnessFinTwo`,
  `Papers.«arxiv-2602.16203».figure1_hierarchy_and_strict_separations`: full inclusion hierarchy,
  non-self-duality of `(Q1)` and `(Q2)`, and strict separation witnesses across all regions.

## Source correspondence

From `note02-27a.tex` (`arXiv:2602.16203v1`, Sections 1–2):

- Section 1 (`\label{sec:1}`, lines 120–125): lattice-general formulation specializing to
  `Finset E` and the integer vector lattice `E → ℤ` (`pi_sup_apply`, `pi_inf_apply`,
  `indicatorLatticeHom`, `intVecMax`, `intVecQuasiNonSubmod`).
- Section 2 (`\label{sec:2}`, lines 144–188): codomain order-duality (`IsQ1Supermodular`–
  `IsQuasisupermodular`, `*_toDual_iff`), conditions **(Q1)**–**(Q4)**, quasisubmodularity,
  weak quasisubmodularity, and disjunctive forms (`isQ1Submodular_iff_lt_or_le`,
  `isQ2Submodular_iff_le_or_lt`, `isQ3Submodular_iff_le_or_le`,
  `isQ3Submodular_iff_inf_le_or_sup_le`, `isQ3Submodular_iff_symm_min_max`).
- Remark 1 (lines 190–201): self-duality of `(Q3)`, `(Q4)`, quasisubmodularity, and
  `TauCeti.IsSubmodular` on `Lᵒᵈ` and Boolean complements; duality between `(Q1)` and `(Q2)`;
  non-self-duality of `(Q1)` and `(Q2)`.
- Remark 2 (lines 203–211): inclusion of quasisubmodularity into `(Q1)` and `(Q2)`, inclusion
  of `(Q1)` and `(Q2)` into `(Q3)`, pointwise union equivalence
  (`isQ3Submodular_iff_forall_q1_or_q2`), and strictness of the global union.
- Lemma 2.1 (`\label{lem:1}`, lines 231–254): `IsQ3Submodular.isQ4Submodular`.
- Remark 3 (`\label{rem:3}`, lines 256–266) and Figure 1 (`\label{fig:1}`, line 218):
  `not_isQ3Submodular_of_chain_witness`, `strictQ4WitnessFinTwo`, and
  `figure1_hierarchy_and_strict_separations`.
-/

@[expose] public section

namespace Papers.arxiv_2602_16203

section CoreDefs

variable {L P : Type*}

/-- A function `f : L → P` on a lattice `L` is `(Q1)`-submodular if for all `x, y : L`,
`f x ≤ f (x ⊓ y)` implies `f (x ⊔ y) ≤ f y`. -/
def IsQ1Submodular {L P : Type*} [Lattice L] [LE P] (f : L → P) : Prop :=
  ∀ x y : L, f x ≤ f (x ⊓ y) → f (x ⊔ y) ≤ f y

/-- Definitional equality for `IsQ1Submodular`. -/
lemma isQ1Submodular_def [Lattice L] [LE P] (f : L → P) :
    IsQ1Submodular f = (∀ x y : L, f x ≤ f (x ⊓ y) → f (x ⊔ y) ≤ f y) :=
  rfl

/-- Unfolding equivalence for `IsQ1Submodular`. -/
@[simp, grind =]
lemma isQ1Submodular_iff [Lattice L] [LE P] (f : L → P) :
    IsQ1Submodular f ↔ ∀ x y : L, f x ≤ f (x ⊓ y) → f (x ⊔ y) ≤ f y :=
  Iff.rfl

/-- Extract the `(Q1)`-submodularity implication at a pair of lattice elements. -/
lemma IsQ1Submodular.apply [Lattice L] [LE P] {f : L → P} (hf : IsQ1Submodular f)
    {x y : L} (h : f x ≤ f (x ⊓ y)) : f (x ⊔ y) ≤ f y :=
  hf x y h

/-- Every constant function on a lattice is `(Q1)`-submodular. -/
theorem isQ1Submodular_const [Lattice L] [Preorder P] (c : P) :
    IsQ1Submodular (fun _ : L ↦ c) :=
  fun _ _ _ ↦ le_rfl

/-- A function `f : L → P` on a lattice `L` is `(Q2)`-submodular if for all `x, y : L`,
`f x < f (x ⊓ y)` implies `f (x ⊔ y) < f y`. -/
def IsQ2Submodular {L P : Type*} [Lattice L] [LT P] (f : L → P) : Prop :=
  ∀ x y : L, f x < f (x ⊓ y) → f (x ⊔ y) < f y

/-- Definitional equality for `IsQ2Submodular`. -/
lemma isQ2Submodular_def [Lattice L] [LT P] (f : L → P) :
    IsQ2Submodular f = (∀ x y : L, f x < f (x ⊓ y) → f (x ⊔ y) < f y) :=
  rfl

/-- Unfolding equivalence for `IsQ2Submodular`. -/
@[simp, grind =]
lemma isQ2Submodular_iff [Lattice L] [LT P] (f : L → P) :
    IsQ2Submodular f ↔ ∀ x y : L, f x < f (x ⊓ y) → f (x ⊔ y) < f y :=
  Iff.rfl

/-- Extract the `(Q2)`-submodularity implication at a pair of lattice elements. -/
lemma IsQ2Submodular.apply [Lattice L] [LT P] {f : L → P} (hf : IsQ2Submodular f)
    {x y : L} (h : f x < f (x ⊓ y)) : f (x ⊔ y) < f y :=
  hf x y h

/-- Every constant function on a lattice is `(Q2)`-submodular. -/
theorem isQ2Submodular_const [Lattice L] [Preorder P] (c : P) :
    IsQ2Submodular (fun _ : L ↦ c) :=
  fun _ _ h ↦ absurd h (lt_irrefl c)

/-- A function `f : L → P` on a lattice `L` is `(Q3)`-submodular if for all `x, y : L`,
`f x < f (x ⊓ y)` implies `f (x ⊔ y) ≤ f y`. -/
def IsQ3Submodular {L P : Type*} [Lattice L] [Preorder P] (f : L → P) : Prop :=
  ∀ x y : L, f x < f (x ⊓ y) → f (x ⊔ y) ≤ f y

/-- Definitional equality for `IsQ3Submodular`. -/
lemma isQ3Submodular_def [Lattice L] [Preorder P] (f : L → P) :
    IsQ3Submodular f = (∀ x y : L, f x < f (x ⊓ y) → f (x ⊔ y) ≤ f y) :=
  rfl

/-- Unfolding equivalence for `IsQ3Submodular`. -/
@[simp, grind =]
lemma isQ3Submodular_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQ3Submodular f ↔ ∀ x y : L, f x < f (x ⊓ y) → f (x ⊔ y) ≤ f y :=
  Iff.rfl

/-- Extract the `(Q3)`-submodularity implication at a pair of lattice elements. -/
lemma IsQ3Submodular.apply [Lattice L] [Preorder P] {f : L → P} (hf : IsQ3Submodular f)
    {x y : L} (h : f x < f (x ⊓ y)) : f (x ⊔ y) ≤ f y :=
  hf x y h

/-- Every constant function on a lattice is `(Q3)`-submodular. -/
theorem isQ3Submodular_const [Lattice L] [Preorder P] (c : P) :
    IsQ3Submodular (fun _ : L ↦ c) :=
  fun _ _ _ ↦ le_rfl

/-- A function `f : L → P` on a lattice `L` valued in a linear order `P` is `(Q4)`-submodular
if `min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y)` for all `x, y : L`. -/
def IsQ4Submodular {L P : Type*} [Lattice L] [LinearOrder P] (f : L → P) : Prop :=
  ∀ x y : L, min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y)

/-- Definitional equality for `IsQ4Submodular`. -/
lemma isQ4Submodular_def [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ4Submodular f = (∀ x y : L, min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y)) :=
  rfl

/-- Unfolding equivalence for `IsQ4Submodular`. -/
@[simp, grind =]
lemma isQ4Submodular_iff [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ4Submodular f ↔ ∀ x y : L, min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y) :=
  Iff.rfl

/-- Extract the `(Q4)`-submodularity inequality at a pair of lattice elements. -/
lemma IsQ4Submodular.apply [Lattice L] [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f)
    (x y : L) : min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y) :=
  hf x y

/-- Every constant function on a lattice is `(Q4)`-submodular. -/
theorem isQ4Submodular_const [Lattice L] [LinearOrder P] (c : P) :
    IsQ4Submodular (fun _ : L ↦ c) :=
  fun _ _ ↦ by simp

/-- A function `f : L → P` on a lattice `L` is quasisubmodular (semistrictly quasisubmodular)
if it is both `(Q1)`-submodular and `(Q2)`-submodular. -/
def IsQuasisubmodular {L P : Type*} [Lattice L] [Preorder P] (f : L → P) : Prop :=
  IsQ1Submodular f ∧ IsQ2Submodular f

/-- Definitional equality for `IsQuasisubmodular`. -/
lemma isQuasisubmodular_def [Lattice L] [Preorder P] (f : L → P) :
    IsQuasisubmodular f = (IsQ1Submodular f ∧ IsQ2Submodular f) :=
  rfl

/-- Unfolding equivalence for `IsQuasisubmodular`. -/
@[simp, grind =]
lemma isQuasisubmodular_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQuasisubmodular f ↔ IsQ1Submodular f ∧ IsQ2Submodular f :=
  Iff.rfl

/-- Every constant function on a lattice is quasisubmodular. -/
theorem isQuasisubmodular_const [Lattice L] [Preorder P] (c : P) :
    IsQuasisubmodular (fun _ : L ↦ c) :=
  ⟨isQ1Submodular_const c, isQ2Submodular_const c⟩

/-- A function `f : L → P` on a lattice `L` is weakly quasisubmodular if it is
`(Q2)`-submodular. -/
def IsWeaklyQuasisubmodular {L P : Type*} [Lattice L] [LT P] (f : L → P) : Prop :=
  IsQ2Submodular f

/-- Definitional equality for `IsWeaklyQuasisubmodular`. -/
lemma isWeaklyQuasisubmodular_def [Lattice L] [LT P] (f : L → P) :
    IsWeaklyQuasisubmodular f = IsQ2Submodular f :=
  rfl

/-- Unfolding equivalence for `IsWeaklyQuasisubmodular`. -/
@[simp, grind =]
lemma isWeaklyQuasisubmodular_iff [Lattice L] [LT P] (f : L → P) :
    IsWeaklyQuasisubmodular f ↔ IsQ2Submodular f :=
  Iff.rfl

/-- Every constant function on a lattice is weakly quasisubmodular. -/
theorem isWeaklyQuasisubmodular_const [Lattice L] [Preorder P] (c : P) :
    IsWeaklyQuasisubmodular (fun _ : L ↦ c) :=
  isQ2Submodular_const c

end CoreDefs

section Specializations

variable {E L M P Q : Type*}

/-- Characterization of `(Q1)`-submodularity for set functions `Finset E → P` in terms of
`∪` and `∩`. -/
theorem isQ1Submodular_finset_iff [DecidableEq E] [LE P] (f : Finset E → P) :
    IsQ1Submodular f ↔ ∀ X Y : Finset E, f X ≤ f (X ∩ Y) → f (X ∪ Y) ≤ f Y :=
  Iff.rfl

/-- Characterization of `(Q2)`-submodularity for set functions `Finset E → P` in terms of
`∪` and `∩`. -/
theorem isQ2Submodular_finset_iff [DecidableEq E] [LT P] (f : Finset E → P) :
    IsQ2Submodular f ↔ ∀ X Y : Finset E, f X < f (X ∩ Y) → f (X ∪ Y) < f Y :=
  Iff.rfl

/-- Characterization of `(Q3)`-submodularity for set functions `Finset E → P` in terms of
`∪` and `∩`. -/
theorem isQ3Submodular_finset_iff [DecidableEq E] [Preorder P] (f : Finset E → P) :
    IsQ3Submodular f ↔ ∀ X Y : Finset E, f X < f (X ∩ Y) → f (X ∪ Y) ≤ f Y :=
  Iff.rfl

/-- Characterization of `(Q4)`-submodularity for set functions `Finset E → P` in terms of
`∪` and `∩`. -/
theorem isQ4Submodular_finset_iff [DecidableEq E] [LinearOrder P] (f : Finset E → P) :
    IsQ4Submodular f ↔ ∀ X Y : Finset E, min (f (X ∪ Y)) (f (X ∩ Y)) ≤ max (f X) (f Y) :=
  Iff.rfl

/-- Characterization of quasisubmodularity for set functions `Finset E → P` in terms of
`∪` and `∩`. -/
theorem isQuasisubmodular_finset_iff [DecidableEq E] [Preorder P] (f : Finset E → P) :
    IsQuasisubmodular f ↔
      (∀ X Y : Finset E, f X ≤ f (X ∩ Y) → f (X ∪ Y) ≤ f Y) ∧
        (∀ X Y : Finset E, f X < f (X ∩ Y) → f (X ∪ Y) < f Y) :=
  Iff.rfl

/-- Coordinatewise evaluation of the join `x ⊔ y` in a function lattice `E → α` valued in a
linear order `α`, specializing directly to the integer vector lattice `E → ℤ`. -/
theorem pi_sup_apply {α : Type*} [LinearOrder α] (x y : E → α) (e : E) :
    (x ⊔ y) e = max (x e) (y e) :=
  rfl

/-- Coordinatewise evaluation of the meet `x ⊓ y` in a function lattice `E → α` valued in a
linear order `α`, specializing directly to the integer vector lattice `E → ℤ`. -/
theorem pi_inf_apply {α : Type*} [LinearOrder α] (x y : E → α) (e : E) :
    (x ⊓ y) e = min (x e) (y e) :=
  rfl

/-- Characteristic-vector embedding of `Finset E` into the integer vector lattice `E → ℤ` as a
lattice homomorphism. -/
def indicatorLatticeHom (E : Type*) [DecidableEq E] : LatticeHom (Finset E) (E → ℤ) where
  toFun X e := if e ∈ X then 1 else 0
  map_sup' X Y := by
    ext e
    change (if e ∈ X ∪ Y then (1 : ℤ) else 0) =
      max (if e ∈ X then 1 else 0) (if e ∈ Y then 1 else 0)
    by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;> simp [hx, hy]
  map_inf' X Y := by
    ext e
    change (if e ∈ X ∩ Y then (1 : ℤ) else 0) =
      min (if e ∈ X then 1 else 0) (if e ∈ Y then 1 else 0)
    by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;> simp [hx, hy]

/-- Evaluation of `indicatorLatticeHom` on a subset `X` and coordinate `e`. -/
theorem indicatorLatticeHom_apply [DecidableEq E] (X : Finset E) (e : E) :
    indicatorLatticeHom E X e = if e ∈ X then 1 else 0 :=
  rfl

/-- `indicatorLatticeHom E` is injective, exhibiting `Finset E` as a sublattice of `E → ℤ`. -/
theorem indicatorLatticeHom_injective (E : Type*) [DecidableEq E] :
    Function.Injective (indicatorLatticeHom E) := by
  intro X Y hXY
  ext e
  have he := congrFun hXY e
  by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;> simp [indicatorLatticeHom_apply, hx, hy] at he ⊢

/-- Precomposition with a lattice homomorphism preserves `(Q1)`-submodularity. -/
theorem IsQ1Submodular.comp_latticeHom [Lattice L] [Lattice M] [LE P] {f : L → P}
    (hf : IsQ1Submodular f) (g : LatticeHom M L) : IsQ1Submodular (f ∘ g) := by
  intro x y h
  simpa only [Function.comp_apply, map_sup, map_inf] using
    hf (g x) (g y) (by simpa only [Function.comp_apply, map_inf] using h)

/-- Precomposition with a lattice homomorphism preserves `(Q2)`-submodularity. -/
theorem IsQ2Submodular.comp_latticeHom [Lattice L] [Lattice M] [LT P] {f : L → P}
    (hf : IsQ2Submodular f) (g : LatticeHom M L) : IsQ2Submodular (f ∘ g) := by
  intro x y h
  simpa only [Function.comp_apply, map_sup, map_inf] using
    hf (g x) (g y) (by simpa only [Function.comp_apply, map_inf] using h)

/-- Precomposition with a lattice homomorphism preserves `(Q3)`-submodularity. -/
theorem IsQ3Submodular.comp_latticeHom [Lattice L] [Lattice M] [Preorder P] {f : L → P}
    (hf : IsQ3Submodular f) (g : LatticeHom M L) : IsQ3Submodular (f ∘ g) := by
  intro x y h
  simpa only [Function.comp_apply, map_sup, map_inf] using
    hf (g x) (g y) (by simpa only [Function.comp_apply, map_inf] using h)

/-- Precomposition with a lattice homomorphism preserves `(Q4)`-submodularity. -/
theorem IsQ4Submodular.comp_latticeHom [Lattice L] [Lattice M] [LinearOrder P] {f : L → P}
    (hf : IsQ4Submodular f) (g : LatticeHom M L) : IsQ4Submodular (f ∘ g) := by
  intro x y
  simpa only [Function.comp_apply, map_sup, map_inf] using hf (g x) (g y)

/-- Precomposition with a lattice homomorphism preserves quasisubmodularity. -/
theorem IsQuasisubmodular.comp_latticeHom [Lattice L] [Lattice M] [Preorder P] {f : L → P}
    (hf : IsQuasisubmodular f) (g : LatticeHom M L) : IsQuasisubmodular (f ∘ g) :=
  ⟨hf.1.comp_latticeHom g, hf.2.comp_latticeHom g⟩

/-- Precomposition with a lattice homomorphism preserves weak quasisubmodularity. -/
theorem IsWeaklyQuasisubmodular.comp_latticeHom [Lattice L] [Lattice M] [LT P] {f : L → P}
    (hf : IsWeaklyQuasisubmodular f) (g : LatticeHom M L) :
    IsWeaklyQuasisubmodular (f ∘ g) :=
  IsQ2Submodular.comp_latticeHom hf g

/-- Precomposition with a domain order isomorphism preserves and reflects `(Q1)`-submodularity. -/
theorem isQ1Submodular_comp_orderIso_iff [Lattice L] [Lattice M] [LE P]
    {f : L → P} (e : M ≃o L) :
    IsQ1Submodular (f ∘ e) ↔ IsQ1Submodular f := by
  refine ⟨fun h x y hx ↦ ?_, fun h ↦ h.comp_latticeHom (e : LatticeHom M L)⟩
  simpa [Function.comp_apply, e.apply_symm_apply] using
    h (e.symm x) (e.symm y) (by simpa [Function.comp_apply, e.apply_symm_apply] using hx)

/-- Precomposition with a domain order isomorphism preserves and reflects `(Q2)`-submodularity. -/
theorem isQ2Submodular_comp_orderIso_iff [Lattice L] [Lattice M] [LT P]
    {f : L → P} (e : M ≃o L) :
    IsQ2Submodular (f ∘ e) ↔ IsQ2Submodular f := by
  refine ⟨fun h x y hx ↦ ?_, fun h ↦ h.comp_latticeHom (e : LatticeHom M L)⟩
  simpa [Function.comp_apply, e.apply_symm_apply] using
    h (e.symm x) (e.symm y) (by simpa [Function.comp_apply, e.apply_symm_apply] using hx)

/-- Precomposition with a domain order isomorphism preserves and reflects `(Q3)`-submodularity. -/
theorem isQ3Submodular_comp_orderIso_iff [Lattice L] [Lattice M] [Preorder P]
    {f : L → P} (e : M ≃o L) :
    IsQ3Submodular (f ∘ e) ↔ IsQ3Submodular f := by
  refine ⟨fun h x y hx ↦ ?_, fun h ↦ h.comp_latticeHom (e : LatticeHom M L)⟩
  simpa [Function.comp_apply, e.apply_symm_apply] using
    h (e.symm x) (e.symm y) (by simpa [Function.comp_apply, e.apply_symm_apply] using hx)

/-- Precomposition with a domain order isomorphism preserves and reflects `(Q4)`-submodularity. -/
theorem isQ4Submodular_comp_orderIso_iff [Lattice L] [Lattice M] [LinearOrder P]
    {f : L → P} (e : M ≃o L) :
    IsQ4Submodular (f ∘ e) ↔ IsQ4Submodular f := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ h.comp_latticeHom (e : LatticeHom M L)⟩
  simpa [Function.comp_apply, e.apply_symm_apply] using h (e.symm x) (e.symm y)

/-- Precomposition with a domain order isomorphism preserves and reflects quasisubmodularity. -/
theorem isQuasisubmodular_comp_orderIso_iff [Lattice L] [Lattice M] [Preorder P]
    {f : L → P} (e : M ≃o L) :
    IsQuasisubmodular (f ∘ e) ↔ IsQuasisubmodular f := by
  simp only [isQuasisubmodular_iff, isQ1Submodular_comp_orderIso_iff,
    isQ2Submodular_comp_orderIso_iff]

/-- Precomposition with an order embedding from a linear order preserves `(Q1)`-submodularity. -/
theorem IsQ1Submodular.comp_orderEmbedding [LinearOrder M] [Lattice L] [LE P]
    {f : L → P} (hf : IsQ1Submodular f) (g : M ↪o L) : IsQ1Submodular (f ∘ g) := by
  intro x y h
  have hsup : g (x ⊔ y) = g x ⊔ g y := g.monotone.map_sup x y
  have hinf : g (x ⊓ y) = g x ⊓ g y := g.monotone.map_inf x y
  simpa only [Function.comp_apply, hsup] using
    hf (g x) (g y) (by simpa only [Function.comp_apply, hinf] using h)

/-- Precomposition with an order embedding from a linear order preserves `(Q2)`-submodularity. -/
theorem IsQ2Submodular.comp_orderEmbedding [LinearOrder M] [Lattice L] [LT P]
    {f : L → P} (hf : IsQ2Submodular f) (g : M ↪o L) : IsQ2Submodular (f ∘ g) := by
  intro x y h
  have hsup : g (x ⊔ y) = g x ⊔ g y := g.monotone.map_sup x y
  have hinf : g (x ⊓ y) = g x ⊓ g y := g.monotone.map_inf x y
  simpa only [Function.comp_apply, hsup] using
    hf (g x) (g y) (by simpa only [Function.comp_apply, hinf] using h)

/-- Precomposition with an order embedding from a linear order preserves `(Q3)`-submodularity. -/
theorem IsQ3Submodular.comp_orderEmbedding [LinearOrder M] [Lattice L] [Preorder P]
    {f : L → P} (hf : IsQ3Submodular f) (g : M ↪o L) : IsQ3Submodular (f ∘ g) := by
  intro x y h
  have hsup : g (x ⊔ y) = g x ⊔ g y := g.monotone.map_sup x y
  have hinf : g (x ⊓ y) = g x ⊓ g y := g.monotone.map_inf x y
  simpa only [Function.comp_apply, hsup] using
    hf (g x) (g y) (by simpa only [Function.comp_apply, hinf] using h)

/-- Precomposition with an order embedding from a linear order preserves `(Q4)`-submodularity. -/
theorem IsQ4Submodular.comp_orderEmbedding [LinearOrder M] [Lattice L] [LinearOrder P]
    {f : L → P} (hf : IsQ4Submodular f) (g : M ↪o L) : IsQ4Submodular (f ∘ g) := by
  intro x y
  have hsup : g (x ⊔ y) = g x ⊔ g y := g.monotone.map_sup x y
  have hinf : g (x ⊓ y) = g x ⊓ g y := g.monotone.map_inf x y
  simpa only [Function.comp_apply, hsup, hinf] using hf (g x) (g y)

/-- Postcomposition with a codomain order embedding preserves and reflects
`(Q1)`-submodularity. -/
theorem isQ1Submodular_orderEmbedding_comp_iff [Lattice L] [Preorder P] [Preorder Q]
    {f : L → P} (g : P ↪o Q) : IsQ1Submodular (g ∘ f) ↔ IsQ1Submodular f := by
  simp [isQ1Submodular_iff, g.le_iff_le]

/-- Postcomposition with a codomain order embedding preserves and reflects
`(Q2)`-submodularity. -/
theorem isQ2Submodular_orderEmbedding_comp_iff [Lattice L] [Preorder P] [Preorder Q]
    {f : L → P} (g : P ↪o Q) : IsQ2Submodular (g ∘ f) ↔ IsQ2Submodular f := by
  simp [isQ2Submodular_iff, g.lt_iff_lt]

/-- Postcomposition with a codomain order embedding preserves and reflects
`(Q3)`-submodularity. -/
theorem isQ3Submodular_orderEmbedding_comp_iff [Lattice L] [Preorder P] [Preorder Q]
    {f : L → P} (g : P ↪o Q) : IsQ3Submodular (g ∘ f) ↔ IsQ3Submodular f := by
  simp [isQ3Submodular_iff, g.lt_iff_lt, g.le_iff_le]

/-- Postcomposition with a codomain order embedding preserves and reflects
`(Q4)`-submodularity. -/
theorem isQ4Submodular_orderEmbedding_comp_iff [Lattice L] [LinearOrder P] [LinearOrder Q]
    {f : L → P} (g : P ↪o Q) : IsQ4Submodular (g ∘ f) ↔ IsQ4Submodular f := by
  simp [isQ4Submodular_iff, g.le_iff_le]

/-- Postcomposition with a codomain order embedding preserves and reflects
quasisubmodularity. -/
theorem isQuasisubmodular_orderEmbedding_comp_iff [Lattice L] [Preorder P] [Preorder Q]
    {f : L → P} (g : P ↪o Q) : IsQuasisubmodular (g ∘ f) ↔ IsQuasisubmodular f := by
  simp only [isQuasisubmodular_iff, isQ1Submodular_orderEmbedding_comp_iff,
    isQ2Submodular_orderEmbedding_comp_iff]

/-- Postcomposition with a strictly monotone codomain transformation preserves and reflects
`(Q1)`-submodularity when the source codomain is linearly ordered. -/
theorem isQ1Submodular_strictMono_comp_iff [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} {g : P → Q} (hg : StrictMono g) :
    IsQ1Submodular (g ∘ f) ↔ IsQ1Submodular f := by
  simp [isQ1Submodular_iff, hg.le_iff_le]

/-- Postcomposition with a strictly monotone codomain transformation preserves and reflects
`(Q2)`-submodularity when the source codomain is linearly ordered. -/
theorem isQ2Submodular_strictMono_comp_iff [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} {g : P → Q} (hg : StrictMono g) :
    IsQ2Submodular (g ∘ f) ↔ IsQ2Submodular f := by
  simp [isQ2Submodular_iff, hg.lt_iff_lt]

/-- Postcomposition with a strictly monotone codomain transformation preserves and reflects
`(Q3)`-submodularity when the source codomain is linearly ordered. -/
theorem isQ3Submodular_strictMono_comp_iff [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} {g : P → Q} (hg : StrictMono g) :
    IsQ3Submodular (g ∘ f) ↔ IsQ3Submodular f := by
  simp [isQ3Submodular_iff, hg.lt_iff_lt, hg.le_iff_le]

/-- Postcomposition with a strictly monotone codomain transformation preserves and reflects
`(Q4)`-submodularity between linear orders. -/
theorem isQ4Submodular_strictMono_comp_iff [Lattice L] [LinearOrder P] [LinearOrder Q]
    {f : L → P} {g : P → Q} (hg : StrictMono g) :
    IsQ4Submodular (g ∘ f) ↔ IsQ4Submodular f := by
  simp [isQ4Submodular_iff, hg.le_iff_le]

/-- Postcomposition with a strictly monotone codomain transformation preserves and reflects
quasisubmodularity when the source codomain is linearly ordered. -/
theorem isQuasisubmodular_strictMono_comp_iff [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} {g : P → Q} (hg : StrictMono g) :
    IsQuasisubmodular (g ∘ f) ↔ IsQuasisubmodular f := by
  simp only [isQuasisubmodular_iff, isQ1Submodular_strictMono_comp_iff hg,
    isQ2Submodular_strictMono_comp_iff hg]

/-- Strictly monotone codomain transformations preserve `(Q1)`-submodularity. -/
theorem IsQ1Submodular.comp_strictMono [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} (hf : IsQ1Submodular f) {g : P → Q} (hg : StrictMono g) :
    IsQ1Submodular (g ∘ f) :=
  (isQ1Submodular_strictMono_comp_iff hg).mpr hf

/-- Strictly monotone codomain transformations preserve `(Q2)`-submodularity. -/
theorem IsQ2Submodular.comp_strictMono [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} (hf : IsQ2Submodular f) {g : P → Q} (hg : StrictMono g) :
    IsQ2Submodular (g ∘ f) :=
  (isQ2Submodular_strictMono_comp_iff hg).mpr hf

/-- Strictly monotone codomain transformations preserve `(Q3)`-submodularity. -/
theorem IsQ3Submodular.comp_strictMono [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} (hf : IsQ3Submodular f) {g : P → Q} (hg : StrictMono g) :
    IsQ3Submodular (g ∘ f) :=
  (isQ3Submodular_strictMono_comp_iff hg).mpr hf

/-- Strictly monotone codomain transformations preserve `(Q4)`-submodularity. -/
theorem IsQ4Submodular.comp_strictMono [Lattice L] [LinearOrder P] [LinearOrder Q]
    {f : L → P} (hf : IsQ4Submodular f) {g : P → Q} (hg : StrictMono g) :
    IsQ4Submodular (g ∘ f) :=
  (isQ4Submodular_strictMono_comp_iff hg).mpr hf

/-- Strictly monotone codomain transformations preserve quasisubmodularity. -/
theorem IsQuasisubmodular.comp_strictMono [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} (hf : IsQuasisubmodular f) {g : P → Q} (hg : StrictMono g) :
    IsQuasisubmodular (g ∘ f) :=
  (isQuasisubmodular_strictMono_comp_iff hg).mpr hf

/-- Strictly monotone codomain transformations preserve weak quasisubmodularity. -/
theorem IsWeaklyQuasisubmodular.comp_strictMono [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} (hf : IsWeaklyQuasisubmodular f) {g : P → Q} (hg : StrictMono g) :
    IsWeaklyQuasisubmodular (g ∘ f) :=
  IsQ2Submodular.comp_strictMono hf hg

end Specializations

section Disjunctive

variable {L P : Type*} [Lattice L] [LinearOrder P]

/-- Disjunctive characterization of `(Q1)`-submodularity over a linear order:
for all `x, y : L`, either `f (x ⊓ y) < f x` or `f (x ⊔ y) ≤ f y`. -/
theorem isQ1Submodular_iff_lt_or_le (f : L → P) :
    IsQ1Submodular f ↔ ∀ x y : L, f (x ⊓ y) < f x ∨ f (x ⊔ y) ≤ f y := by
  refine ⟨fun hf x y ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rcases lt_or_ge (f (x ⊓ y)) (f x) with hlt | hle
    · exact Or.inl hlt
    · exact Or.inr (hf x y hle)
  · rcases h x y with hlt | hle
    · exact absurd hxy (not_le_of_gt hlt)
    · exact hle

/-- Disjunctive characterization of `(Q2)`-submodularity over a linear order:
for all `x, y : L`, either `f (x ⊓ y) ≤ f x` or `f (x ⊔ y) < f y`. -/
theorem isQ2Submodular_iff_le_or_lt (f : L → P) :
    IsQ2Submodular f ↔ ∀ x y : L, f (x ⊓ y) ≤ f x ∨ f (x ⊔ y) < f y := by
  refine ⟨fun hf x y ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rcases le_or_gt (f (x ⊓ y)) (f x) with hle | hlt
    · exact Or.inl hle
    · exact Or.inr (hf x y hlt)
  · rcases h x y with hle | hlt
    · exact absurd hxy (not_lt_of_ge hle)
    · exact hlt

/-- Disjunctive characterization of `(Q3)`-submodularity over a linear order:
for all `x, y : L`, either `f (x ⊓ y) ≤ f x` or `f (x ⊔ y) ≤ f y`. -/
theorem isQ3Submodular_iff_le_or_le (f : L → P) :
    IsQ3Submodular f ↔ ∀ x y : L, f (x ⊓ y) ≤ f x ∨ f (x ⊔ y) ≤ f y := by
  refine ⟨fun hf x y ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rcases le_or_gt (f (x ⊓ y)) (f x) with hle | hlt
    · exact Or.inl hle
    · exact Or.inr (hf x y hlt)
  · rcases h x y with hle | hle
    · exact absurd hxy (not_lt_of_ge hle)
    · exact hle

/-- Alias for `isQ3Submodular_iff_le_or_le` emphasizing the meet-and-join disjunction. -/
theorem isQ3Submodular_iff_inf_le_or_sup_le (f : L → P) :
    IsQ3Submodular f ↔ ∀ x y : L, f (x ⊓ y) ≤ f x ∨ f (x ⊔ y) ≤ f y :=
  isQ3Submodular_iff_le_or_le f

/-- If `f` is `(Q3)`-submodular and `max (f x) (f y) < f (x ⊓ y)`, then
`f (x ⊔ y) ≤ min (f x) (f y)`. -/
theorem IsQ3Submodular.le_min_of_max_lt_inf {f : L → P} (hf : IsQ3Submodular f)
    {x y : L} (h : max (f x) (f y) < f (x ⊓ y)) : f (x ⊔ y) ≤ min (f x) (f y) := by
  have hx : f x < f (x ⊓ y) := lt_of_le_of_lt (le_max_left _ _) h
  have hy : f y < f (y ⊓ x) := by
    rw [inf_comm]
    exact lt_of_le_of_lt (le_max_right _ _) h
  exact le_min (by simpa [sup_comm] using hf y x hy) (hf x y hx)

/-- Symmetric two-variable characterization of `(Q3)`-submodularity in terms of `min` and
`max`: for every pair `x, y : L`, either `f (x ⊓ y) ≤ min (f x) (f y)`, or
`f (x ⊔ y) ≤ min (f x) (f y)`, or `max (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y)`. -/
theorem isQ3Submodular_iff_symm_min_max (f : L → P) :
    IsQ3Submodular f ↔
      ∀ x y : L,
        f (x ⊓ y) ≤ min (f x) (f y) ∨
        f (x ⊔ y) ≤ min (f x) (f y) ∨
        max (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y) := by
  refine ⟨fun hf x y ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hxy' : f (x ⊓ y) ≤ f x ∨ f (x ⊔ y) ≤ f y := (isQ3Submodular_iff_le_or_le f).mp hf x y
    have hyx' : f (x ⊓ y) ≤ f y ∨ f (x ⊔ y) ≤ f x := by
      simpa [inf_comm, sup_comm] using (isQ3Submodular_iff_le_or_le f).mp hf y x
    rcases hxy' with hix | hsy <;> rcases hyx' with hiy | hsx
    · exact Or.inl (le_min hix hiy)
    · exact Or.inr (Or.inr (max_le (le_trans hsx (le_max_left _ _))
        (le_trans hix (le_max_left _ _))))
    · exact Or.inr (Or.inr (max_le (le_trans hsy (le_max_right _ _))
        (le_trans hiy (le_max_right _ _))))
    · exact Or.inr (Or.inl (le_min hsx hsy))
  · rcases h x y with hinf | hsup | hmax
    · exact absurd hxy (not_lt_of_ge (le_trans hinf (min_le_left _ _)))
    · exact le_trans hsup (min_le_right _ _)
    · have hinfMax : f (x ⊓ y) ≤ max (f x) (f y) := le_trans (le_max_right _ _) hmax
      have hsupMax : f (x ⊔ y) ≤ max (f x) (f y) := le_trans (le_max_left _ _) hmax
      rcases le_total (f x) (f y) with hle | hlt
      · rwa [max_eq_right hle] at hsupMax
      · have hfx : f (x ⊓ y) ≤ f x := by rwa [max_eq_left hlt] at hinfMax
        exact absurd hxy (not_lt_of_ge hfx)

end Disjunctive

section Duality

variable {L P : Type*}

/-- A function `f : L → P` is `(Q1)`-supermodular if for all `x, y : L`,
`f (x ⊓ y) ≤ f x` implies `f y ≤ f (x ⊔ y)`. -/
def IsQ1Supermodular {L P : Type*} [Lattice L] [LE P] (f : L → P) : Prop :=
  ∀ x y : L, f (x ⊓ y) ≤ f x → f y ≤ f (x ⊔ y)

/-- Definitional equality for `IsQ1Supermodular`. -/
lemma isQ1Supermodular_def [Lattice L] [LE P] (f : L → P) :
    IsQ1Supermodular f = (∀ x y : L, f (x ⊓ y) ≤ f x → f y ≤ f (x ⊔ y)) :=
  rfl

/-- Unfolding equivalence for `IsQ1Supermodular`. -/
@[simp, grind =]
lemma isQ1Supermodular_iff [Lattice L] [LE P] (f : L → P) :
    IsQ1Supermodular f ↔ ∀ x y : L, f (x ⊓ y) ≤ f x → f y ≤ f (x ⊔ y) :=
  Iff.rfl

/-- Extract the `(Q1)`-supermodularity implication at a pair of lattice elements. -/
lemma IsQ1Supermodular.apply [Lattice L] [LE P] {f : L → P} (hf : IsQ1Supermodular f)
    {x y : L} (h : f (x ⊓ y) ≤ f x) : f y ≤ f (x ⊔ y) :=
  hf x y h

/-- A function `f : L → P` is `(Q2)`-supermodular if for all `x, y : L`,
`f (x ⊓ y) < f x` implies `f y < f (x ⊔ y)`. -/
def IsQ2Supermodular {L P : Type*} [Lattice L] [LT P] (f : L → P) : Prop :=
  ∀ x y : L, f (x ⊓ y) < f x → f y < f (x ⊔ y)

/-- Definitional equality for `IsQ2Supermodular`. -/
lemma isQ2Supermodular_def [Lattice L] [LT P] (f : L → P) :
    IsQ2Supermodular f = (∀ x y : L, f (x ⊓ y) < f x → f y < f (x ⊔ y)) :=
  rfl

/-- Unfolding equivalence for `IsQ2Supermodular`. -/
@[simp, grind =]
lemma isQ2Supermodular_iff [Lattice L] [LT P] (f : L → P) :
    IsQ2Supermodular f ↔ ∀ x y : L, f (x ⊓ y) < f x → f y < f (x ⊔ y) :=
  Iff.rfl

/-- Extract the `(Q2)`-supermodularity implication at a pair of lattice elements. -/
lemma IsQ2Supermodular.apply [Lattice L] [LT P] {f : L → P} (hf : IsQ2Supermodular f)
    {x y : L} (h : f (x ⊓ y) < f x) : f y < f (x ⊔ y) :=
  hf x y h

/-- A function `f : L → P` is `(Q3)`-supermodular if for all `x, y : L`,
`f (x ⊓ y) < f x` implies `f y ≤ f (x ⊔ y)`. -/
def IsQ3Supermodular {L P : Type*} [Lattice L] [Preorder P] (f : L → P) : Prop :=
  ∀ x y : L, f (x ⊓ y) < f x → f y ≤ f (x ⊔ y)

/-- Definitional equality for `IsQ3Supermodular`. -/
lemma isQ3Supermodular_def [Lattice L] [Preorder P] (f : L → P) :
    IsQ3Supermodular f = (∀ x y : L, f (x ⊓ y) < f x → f y ≤ f (x ⊔ y)) :=
  rfl

/-- Unfolding equivalence for `IsQ3Supermodular`. -/
@[simp, grind =]
lemma isQ3Supermodular_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQ3Supermodular f ↔ ∀ x y : L, f (x ⊓ y) < f x → f y ≤ f (x ⊔ y) :=
  Iff.rfl

/-- Extract the `(Q3)`-supermodularity implication at a pair of lattice elements. -/
lemma IsQ3Supermodular.apply [Lattice L] [Preorder P] {f : L → P} (hf : IsQ3Supermodular f)
    {x y : L} (h : f (x ⊓ y) < f x) : f y ≤ f (x ⊔ y) :=
  hf x y h

/-- A function `f : L → P` valued in a linear order `P` is `(Q4)`-supermodular if
`min (f x) (f y) ≤ max (f (x ⊔ y)) (f (x ⊓ y))` for all `x, y : L`. -/
def IsQ4Supermodular {L P : Type*} [Lattice L] [LinearOrder P] (f : L → P) : Prop :=
  ∀ x y : L, min (f x) (f y) ≤ max (f (x ⊔ y)) (f (x ⊓ y))

/-- Definitional equality for `IsQ4Supermodular`. -/
lemma isQ4Supermodular_def [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ4Supermodular f = (∀ x y : L, min (f x) (f y) ≤ max (f (x ⊔ y)) (f (x ⊓ y))) :=
  rfl

/-- Unfolding equivalence for `IsQ4Supermodular`. -/
@[simp, grind =]
lemma isQ4Supermodular_iff [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ4Supermodular f ↔ ∀ x y : L, min (f x) (f y) ≤ max (f (x ⊔ y)) (f (x ⊓ y)) :=
  Iff.rfl

/-- Extract the `(Q4)`-supermodularity inequality at a pair of lattice elements. -/
lemma IsQ4Supermodular.apply [Lattice L] [LinearOrder P] {f : L → P} (hf : IsQ4Supermodular f)
    (x y : L) : min (f x) (f y) ≤ max (f (x ⊔ y)) (f (x ⊓ y)) :=
  hf x y

/-- A function `f : L → P` is quasisupermodular if it is both `(Q1)`-supermodular and
`(Q2)`-supermodular. -/
def IsQuasisupermodular {L P : Type*} [Lattice L] [Preorder P] (f : L → P) : Prop :=
  IsQ1Supermodular f ∧ IsQ2Supermodular f

/-- Definitional equality for `IsQuasisupermodular`. -/
lemma isQuasisupermodular_def [Lattice L] [Preorder P] (f : L → P) :
    IsQuasisupermodular f = (IsQ1Supermodular f ∧ IsQ2Supermodular f) :=
  rfl

/-- Unfolding equivalence for `IsQuasisupermodular`. -/
@[simp, grind =]
lemma isQuasisupermodular_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQuasisupermodular f ↔ IsQ1Supermodular f ∧ IsQ2Supermodular f :=
  Iff.rfl

/-- `(Q1)`-submodularity into the order dual `Pᵒᵈ` is `(Q1)`-supermodularity into `P`. -/
theorem isQ1Submodular_toDual_iff [Lattice L] [LE P] (f : L → P) :
    IsQ1Submodular (OrderDual.toDual ∘ f) ↔ IsQ1Supermodular f :=
  Iff.rfl

/-- `(Q2)`-submodularity into the order dual `Pᵒᵈ` is `(Q2)`-supermodularity into `P`. -/
theorem isQ2Submodular_toDual_iff [Lattice L] [LT P] (f : L → P) :
    IsQ2Submodular (OrderDual.toDual ∘ f) ↔ IsQ2Supermodular f :=
  Iff.rfl

/-- `(Q3)`-submodularity into the order dual `Pᵒᵈ` is `(Q3)`-supermodularity into `P`. -/
theorem isQ3Submodular_toDual_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQ3Submodular (OrderDual.toDual ∘ f) ↔ IsQ3Supermodular f :=
  Iff.rfl

/-- `(Q4)`-submodularity into the order dual `Pᵒᵈ` is `(Q4)`-supermodularity into `P`. -/
theorem isQ4Submodular_toDual_iff [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ4Submodular (OrderDual.toDual ∘ f) ↔ IsQ4Supermodular f := by
  simp only [isQ4Submodular_iff, isQ4Supermodular_iff, Function.comp_apply]
  rfl

/-- Quasisubmodularity into the order dual `Pᵒᵈ` is quasisupermodularity into `P`. -/
theorem isQuasisubmodular_toDual_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQuasisubmodular (OrderDual.toDual ∘ f) ↔ IsQuasisupermodular f :=
  Iff.rfl

/-- `(Q1)`-supermodularity into the order dual `Pᵒᵈ` is `(Q1)`-submodularity into `P`. -/
theorem isQ1Supermodular_toDual_iff [Lattice L] [LE P] (f : L → P) :
    IsQ1Supermodular (OrderDual.toDual ∘ f) ↔ IsQ1Submodular f :=
  Iff.rfl

/-- `(Q2)`-supermodularity into the order dual `Pᵒᵈ` is `(Q2)`-submodularity into `P`. -/
theorem isQ2Supermodular_toDual_iff [Lattice L] [LT P] (f : L → P) :
    IsQ2Supermodular (OrderDual.toDual ∘ f) ↔ IsQ2Submodular f :=
  Iff.rfl

/-- `(Q3)`-supermodularity into the order dual `Pᵒᵈ` is `(Q3)`-submodularity into `P`. -/
theorem isQ3Supermodular_toDual_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQ3Supermodular (OrderDual.toDual ∘ f) ↔ IsQ3Submodular f :=
  Iff.rfl

/-- `(Q4)`-supermodularity into the order dual `Pᵒᵈ` is `(Q4)`-submodularity into `P`. -/
theorem isQ4Supermodular_toDual_iff [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ4Supermodular (OrderDual.toDual ∘ f) ↔ IsQ4Submodular f := by
  simp only [isQ4Supermodular_iff, isQ4Submodular_iff, Function.comp_apply]
  rfl

/-- Quasisupermodularity into the order dual `Pᵒᵈ` is quasisubmodularity into `P`. -/
theorem isQuasisupermodular_toDual_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQuasisupermodular (OrderDual.toDual ∘ f) ↔ IsQuasisubmodular f :=
  Iff.rfl

/-- Negation reverses codomain order, turning `(Q1)`-submodularity into `(Q1)`-supermodularity. -/
theorem isQ1Submodular_neg_iff [Lattice L] [AddCommGroup P] [Preorder P] [IsOrderedAddMonoid P]
    (f : L → P) : IsQ1Submodular (fun x ↦ -f x) ↔ IsQ1Supermodular f := by
  simp [isQ1Submodular_iff, isQ1Supermodular_iff]

/-- Negation turns `(Q2)`-submodularity into `(Q2)`-supermodularity. -/
theorem isQ2Submodular_neg_iff [Lattice L] [AddCommGroup P] [Preorder P] [IsOrderedAddMonoid P]
    (f : L → P) : IsQ2Submodular (fun x ↦ -f x) ↔ IsQ2Supermodular f := by
  simp only [isQ2Submodular_iff, isQ2Supermodular_iff, lt_iff_le_not_ge, neg_le_neg_iff]

/-- Negation turns `(Q3)`-submodularity into `(Q3)`-supermodularity. -/
theorem isQ3Submodular_neg_iff [Lattice L] [AddCommGroup P] [Preorder P] [IsOrderedAddMonoid P]
    (f : L → P) : IsQ3Submodular (fun x ↦ -f x) ↔ IsQ3Supermodular f := by
  simp only [isQ3Submodular_iff, isQ3Supermodular_iff, lt_iff_le_not_ge, neg_le_neg_iff]

/-- Negation turns `(Q4)`-submodularity into `(Q4)`-supermodularity. -/
theorem isQ4Submodular_neg_iff [Lattice L] [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]
    (f : L → P) : IsQ4Submodular (fun x ↦ -f x) ↔ IsQ4Supermodular f := by
  simp only [isQ4Submodular_iff, isQ4Supermodular_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [min_le_iff, le_max_iff, le_max_iff, min_le_iff, le_max_iff, le_max_iff]
  simp only [neg_le_neg_iff]
  tauto

/-- Negation turns quasisubmodularity into quasisupermodularity. -/
theorem isQuasisubmodular_neg_iff [Lattice L] [AddCommGroup P] [Preorder P]
    [IsOrderedAddMonoid P] (f : L → P) :
    IsQuasisubmodular (fun x ↦ -f x) ↔ IsQuasisupermodular f := by
  simp only [isQuasisubmodular_iff, isQuasisupermodular_iff, isQ1Submodular_neg_iff,
    isQ2Submodular_neg_iff]

/-- `(Q3)`-submodularity is self-dual under reversing the domain lattice `L` (`Lᵒᵈ`). -/
theorem isQ3Submodular_orderDual_iff [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ3Submodular (f ∘ OrderDual.ofDual) ↔ IsQ3Submodular f := by
  refine ⟨fun h x y hlt ↦ ?_, fun h x y hlt ↦ ?_⟩
  · by_contra hgt
    have hlt' : f y < f (x ⊔ y) := lt_of_not_ge hgt
    have hle := h (OrderDual.toDual y) (OrderDual.toDual x)
      (by simpa [Function.comp_apply, sup_comm] using hlt')
    have hle' : f (x ⊓ y) ≤ f x := by simpa [Function.comp_apply, inf_comm] using hle
    exact absurd hlt (not_lt_of_ge hle')
  · by_contra hgt
    have hlt' : f (OrderDual.ofDual y) < f (OrderDual.ofDual y ⊓ OrderDual.ofDual x) := by
      simpa [Function.comp_apply, inf_comm] using lt_of_not_ge hgt
    have hle := h (OrderDual.ofDual y) (OrderDual.ofDual x) hlt'
    have hle' : f (OrderDual.ofDual x ⊔ OrderDual.ofDual y) ≤ f (OrderDual.ofDual x) := by
      simpa [sup_comm] using hle
    exact absurd hlt (not_lt_of_ge hle')

/-- `(Q4)`-submodularity is self-dual under reversing the domain lattice `L` (`Lᵒᵈ`). -/
theorem isQ4Submodular_orderDual_iff [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ4Submodular (f ∘ OrderDual.ofDual) ↔ IsQ4Submodular f := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa [Function.comp_apply, min_comm] using h (OrderDual.toDual x) (OrderDual.toDual y)
  · simpa [Function.comp_apply, min_comm] using h (OrderDual.ofDual x) (OrderDual.ofDual y)

/-- Over a linear order `P`, `(Q2)`-submodularity is equivalent to `(Q1)`-submodularity on the
dual domain lattice `Lᵒᵈ`. -/
theorem isQ2Submodular_iff_isQ1Submodular_orderDual [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ2Submodular f ↔ IsQ1Submodular (f ∘ OrderDual.ofDual) := by
  refine ⟨fun h x y hle ↦ ?_, fun h x y hlt ↦ ?_⟩
  · by_contra hlt
    have hgt : f (OrderDual.ofDual y) < f (OrderDual.ofDual y ⊓ OrderDual.ofDual x) := by
      simpa [inf_comm] using lt_of_not_ge hlt
    have hres := h (OrderDual.ofDual y) (OrderDual.ofDual x) hgt
    have hres' : f (OrderDual.ofDual x ⊔ OrderDual.ofDual y) < f (OrderDual.ofDual x) := by
      simpa [sup_comm] using hres
    exact absurd hle (not_le_of_gt hres')
  · by_contra hge
    have hle : f y ≤ f (x ⊔ y) := le_of_not_gt hge
    have hres := h (OrderDual.toDual y) (OrderDual.toDual x)
      (by simpa [Function.comp_apply, sup_comm] using hle)
    have hres' : f (x ⊓ y) ≤ f x := by simpa [Function.comp_apply, inf_comm] using hres
    exact absurd hlt (not_lt_of_ge hres')

/-- Over a linear order `P`, `(Q1)`-submodularity is equivalent to `(Q2)`-submodularity on the
dual domain lattice `Lᵒᵈ`. -/
theorem isQ1Submodular_iff_isQ2Submodular_orderDual [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ1Submodular f ↔ IsQ2Submodular (f ∘ OrderDual.ofDual) := by
  have hdual := isQ2Submodular_iff_isQ1Submodular_orderDual (f ∘ OrderDual.ofDual)
  simpa [Function.comp_def] using hdual.symm

/-- Over a linear order `P`, quasisubmodularity is self-dual on the dual domain lattice `Lᵒᵈ`. -/
theorem isQuasisubmodular_orderDual_iff [Lattice L] [LinearOrder P] (f : L → P) :
    IsQuasisubmodular (f ∘ OrderDual.ofDual) ↔ IsQuasisubmodular f := by
  rw [isQuasisubmodular_iff, isQuasisubmodular_iff,
    ← isQ2Submodular_iff_isQ1Submodular_orderDual,
    ← isQ1Submodular_iff_isQ2Submodular_orderDual, and_comm]

/-- `(Q3)`-submodularity is invariant under Boolean complementation `X ↦ f Xᶜ`. -/
theorem isQ3Submodular_compl_iff {B : Type*} [BooleanAlgebra B] [LinearOrder P] (f : B → P) :
    IsQ3Submodular (fun X : B ↦ f Xᶜ) ↔ IsQ3Submodular f := by
  rw [← isQ3Submodular_orderDual_iff f]
  exact isQ3Submodular_comp_orderIso_iff (OrderIso.compl B)

/-- `(Q4)`-submodularity is invariant under Boolean complementation `X ↦ f Xᶜ`. -/
theorem isQ4Submodular_compl_iff {B : Type*} [BooleanAlgebra B] [LinearOrder P] (f : B → P) :
    IsQ4Submodular (fun X : B ↦ f Xᶜ) ↔ IsQ4Submodular f := by
  rw [← isQ4Submodular_orderDual_iff f]
  exact isQ4Submodular_comp_orderIso_iff (OrderIso.compl B)

/-- Over a linear order `P`, `(Q2)`-submodularity is equivalent to `(Q1)`-submodularity of the
complement-dual function `X ↦ f Xᶜ`. -/
theorem isQ2Submodular_iff_isQ1Submodular_compl {B : Type*} [BooleanAlgebra B] [LinearOrder P]
    (f : B → P) : IsQ2Submodular f ↔ IsQ1Submodular (fun X : B ↦ f Xᶜ) := by
  rw [isQ2Submodular_iff_isQ1Submodular_orderDual f]
  exact (isQ1Submodular_comp_orderIso_iff (OrderIso.compl B)).symm

/-- Over a linear order `P`, `(Q1)`-submodularity is equivalent to `(Q2)`-submodularity of the
complement-dual function `X ↦ f Xᶜ`. -/
theorem isQ1Submodular_iff_isQ2Submodular_compl {B : Type*} [BooleanAlgebra B] [LinearOrder P]
    (f : B → P) : IsQ1Submodular f ↔ IsQ2Submodular (fun X : B ↦ f Xᶜ) := by
  rw [isQ1Submodular_iff_isQ2Submodular_orderDual f]
  exact (isQ2Submodular_comp_orderIso_iff (OrderIso.compl B)).symm

/-- Over a linear order `P`, quasisubmodularity is invariant under Boolean complementation
`X ↦ f Xᶜ`. -/
theorem isQuasisubmodular_compl_iff {B : Type*} [BooleanAlgebra B] [LinearOrder P]
    (f : B → P) : IsQuasisubmodular (fun X : B ↦ f Xᶜ) ↔ IsQuasisubmodular f := by
  rw [← isQuasisubmodular_orderDual_iff f]
  exact isQuasisubmodular_comp_orderIso_iff (OrderIso.compl B)

/-- Ordinary submodularity (`TauCeti.IsSubmodular`) is self-dual on the dual lattice `Lᵒᵈ`. -/
theorem isSubmodular_orderDual_iff {K : Type*} [Lattice L] [AddCommSemigroup K] [LE K]
    (f : L → K) : TauCeti.IsSubmodular (f ∘ OrderDual.ofDual) ↔ TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def, TauCeti.isSubmodular_def]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa [Function.comp_apply, add_comm] using h (OrderDual.toDual x) (OrderDual.toDual y)
  · simpa [Function.comp_apply, add_comm] using h (OrderDual.ofDual x) (OrderDual.ofDual y)

/-- Ordinary submodularity (`TauCeti.IsSubmodular`) is invariant under Boolean complementation
`X ↦ f Xᶜ`. -/
theorem isSubmodular_compl_iff {B K : Type*} [BooleanAlgebra B] [AddCommSemigroup K] [LE K]
    (f : B → K) : TauCeti.IsSubmodular (fun X : B ↦ f Xᶜ) ↔ TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def, TauCeti.isSubmodular_def]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa [compl_sup, compl_inf, compl_compl, add_comm] using h xᶜ yᶜ
  · simpa [compl_sup, compl_inf, add_comm] using h xᶜ yᶜ

/-- Every ordinary submodular function taking values in a linearly ordered cancellative additive
commutative monoid is `(Q1)`-submodular. -/
theorem IsQ1Submodular.of_isSubmodular [Lattice L] [AddCommMonoid P] [LinearOrder P]
    [IsOrderedCancelAddMonoid P] {f : L → P} (hf : TauCeti.IsSubmodular f) :
    IsQ1Submodular f := by
  intro x y h
  have h1 : f (x ⊔ y) + f x ≤ f (x ⊔ y) + f (x ⊓ y) := add_le_add_right h (f (x ⊔ y))
  have h2 : f (x ⊔ y) + f x ≤ f y + f x :=
    h1.trans ((hf.apply x y).trans_eq (add_comm (f x) (f y)))
  exact le_of_add_le_add_right h2

/-- Every ordinary submodular function taking values in a linearly ordered cancellative additive
commutative monoid is `(Q2)`-submodular. -/
theorem IsQ2Submodular.of_isSubmodular [Lattice L] [AddCommMonoid P] [LinearOrder P]
    [IsOrderedCancelAddMonoid P] {f : L → P} (hf : TauCeti.IsSubmodular f) :
    IsQ2Submodular f := by
  intro x y h
  have h1 : f (x ⊔ y) + f x < f (x ⊔ y) + f (x ⊓ y) := add_lt_add_right h (f (x ⊔ y))
  have h2 : f (x ⊔ y) + f x < f y + f x :=
    lt_of_lt_of_le h1 ((hf.apply x y).trans_eq (add_comm (f x) (f y)))
  exact lt_of_add_lt_add_right h2

/-- Every ordinary submodular function taking values in a linearly ordered cancellative additive
commutative monoid is quasisubmodular. -/
theorem IsQuasisubmodular.of_isSubmodular [Lattice L] [AddCommMonoid P] [LinearOrder P]
    [IsOrderedCancelAddMonoid P] {f : L → P} (hf : TauCeti.IsSubmodular f) :
    IsQuasisubmodular f :=
  ⟨IsQ1Submodular.of_isSubmodular hf, IsQ2Submodular.of_isSubmodular hf⟩

end Duality

section Hierarchy

variable {L P : Type*}

/-- Every quasisubmodular function is `(Q1)`-submodular. -/
theorem IsQuasisubmodular.isQ1Submodular [Lattice L] [Preorder P] {f : L → P}
    (hf : IsQuasisubmodular f) : IsQ1Submodular f :=
  hf.1

/-- Every quasisubmodular function is `(Q2)`-submodular. -/
theorem IsQuasisubmodular.isQ2Submodular [Lattice L] [Preorder P] {f : L → P}
    (hf : IsQuasisubmodular f) : IsQ2Submodular f :=
  hf.2

/-- Every `(Q1)`-submodular function into a preorder is `(Q3)`-submodular. -/
theorem IsQ1Submodular.isQ3Submodular [Lattice L] [Preorder P] {f : L → P}
    (hf : IsQ1Submodular f) : IsQ3Submodular f :=
  fun x y h ↦ hf x y (le_of_lt h)

/-- Every `(Q2)`-submodular function into a preorder is `(Q3)`-submodular. -/
theorem IsQ2Submodular.isQ3Submodular [Lattice L] [Preorder P] {f : L → P}
    (hf : IsQ2Submodular f) : IsQ3Submodular f :=
  fun x y h ↦ le_of_lt (hf x y h)

/-- Every quasisubmodular function is `(Q3)`-submodular. -/
theorem IsQuasisubmodular.isQ3Submodular [Lattice L] [Preorder P] {f : L → P}
    (hf : IsQuasisubmodular f) : IsQ3Submodular f :=
  hf.isQ1Submodular.isQ3Submodular

/-- Every weakly quasisubmodular function into a preorder is `(Q3)`-submodular. -/
theorem IsWeaklyQuasisubmodular.isQ3Submodular [Lattice L] [Preorder P] {f : L → P}
    (hf : IsWeaklyQuasisubmodular f) : IsQ3Submodular f :=
  IsQ2Submodular.isQ3Submodular hf

/-- Pointwise disjunction characterization of `(Q3)`-submodularity: over a linear order `P`,
`f` is `(Q3)`-submodular if and only if for every pair `x, y : L`, either the `(Q1)` condition or
the `(Q2)` condition holds at `(x, y)`. -/
theorem isQ3Submodular_iff_forall_q1_or_q2 [Lattice L] [LinearOrder P] (f : L → P) :
    IsQ3Submodular f ↔
      ∀ x y : L,
        (f x ≤ f (x ⊓ y) → f (x ⊔ y) ≤ f y) ∨ (f x < f (x ⊓ y) → f (x ⊔ y) < f y) := by
  refine ⟨fun hf x y ↦ ?_, fun h x y hlt ↦ ?_⟩
  · rcases lt_or_ge (f x) (f (x ⊓ y)) with hlt | hle
    · exact Or.inl (fun _ ↦ hf x y hlt)
    · exact Or.inr (fun hlt ↦ absurd hlt (not_lt_of_ge hle))
  · rcases h x y with h1 | h2
    · exact h1 (le_of_lt hlt)
    · exact le_of_lt (h2 hlt)

/-- Every `(Q3)`-submodular function into a linear order is `(Q4)`-submodular. -/
theorem IsQ3Submodular.isQ4Submodular [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQ3Submodular f) : IsQ4Submodular f := by
  intro x y
  rcases le_or_gt (f (x ⊓ y)) (f x) with hle | hlt
  · exact (min_le_right _ _).trans (hle.trans (le_max_left _ _))
  · exact (min_le_left _ _).trans ((hf x y hlt).trans (le_max_right _ _))

/-- Every `(Q1)`-submodular function into a linear order is `(Q4)`-submodular. -/
theorem IsQ1Submodular.isQ4Submodular [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQ1Submodular f) : IsQ4Submodular f :=
  hf.isQ3Submodular.isQ4Submodular

/-- Every `(Q2)`-submodular function into a linear order is `(Q4)`-submodular. -/
theorem IsQ2Submodular.isQ4Submodular [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQ2Submodular f) : IsQ4Submodular f :=
  hf.isQ3Submodular.isQ4Submodular

/-- Every quasisubmodular function into a linear order is `(Q4)`-submodular. -/
theorem IsQuasisubmodular.isQ4Submodular [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQuasisubmodular f) : IsQ4Submodular f :=
  hf.isQ3Submodular.isQ4Submodular

/-- Every weakly quasisubmodular function into a linear order is `(Q4)`-submodular. -/
theorem IsWeaklyQuasisubmodular.isQ4Submodular [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsWeaklyQuasisubmodular f) : IsQ4Submodular f :=
  hf.isQ3Submodular.isQ4Submodular

/-- Every ordinary submodular function into a linearly ordered cancellative additive commutative
monoid is `(Q3)`-submodular. -/
theorem IsQ3Submodular.of_isSubmodular [Lattice L] [AddCommMonoid P] [LinearOrder P]
    [IsOrderedCancelAddMonoid P] {f : L → P} (hf : TauCeti.IsSubmodular f) :
    IsQ3Submodular f :=
  (IsQ1Submodular.of_isSubmodular hf).isQ3Submodular

/-- Every ordinary submodular function into a linearly ordered cancellative additive commutative
monoid is `(Q4)`-submodular. -/
theorem IsQ4Submodular.of_isSubmodular [Lattice L] [AddCommMonoid P] [LinearOrder P]
    [IsOrderedCancelAddMonoid P] {f : L → P} (hf : TauCeti.IsSubmodular f) :
    IsQ4Submodular f :=
  (IsQ3Submodular.of_isSubmodular hf).isQ4Submodular

end Hierarchy

section Witnesses

/-- Pairwise strict separation mechanism between `(Q4)` and `(Q3)`: if
`f x < f (x ⊓ y) < f y < f (x ⊔ y)`, then the `(Q4)` max-min inequality holds at `(x, y)` while
the `(Q3)` implication fails at `(x, y)`. -/
theorem not_isQ3Submodular_of_chain_witness {L P : Type*} [Lattice L] [LinearOrder P]
    {f : L → P} {x y : L} (h : f x < f (x ⊓ y) ∧ f (x ⊓ y) < f y ∧ f y < f (x ⊔ y)) :
    min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y) ∧ ¬ (f x < f (x ⊓ y) → f (x ⊔ y) ≤ f y) := by
  refine ⟨?_, fun hq3 ↦ not_le_of_gt h.2.2 (hq3 h.1)⟩
  have h1 : min (f (x ⊔ y)) (f (x ⊓ y)) ≤ f (x ⊓ y) := min_le_right _ _
  have h2 : f (x ⊓ y) ≤ f y := le_of_lt h.2.1
  have h3 : f y ≤ max (f x) (f y) := le_max_right _ _
  exact h1.trans (h2.trans h3)

private lemma isQ1_of_comparable {L P : Type*} [Lattice L] [Preorder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : f x ≤ f (x ⊓ y) → f (x ⊔ y) ≤ f y := by
  rcases h with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact fun _ ↦ le_rfl
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    exact id

private lemma isQ2_of_comparable {L P : Type*} [Lattice L] [Preorder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : f x < f (x ⊓ y) → f (x ⊔ y) < f y := by
  rcases h with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact fun hlt ↦ absurd hlt (lt_irrefl _)
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    exact id

private lemma isQ3_of_comparable {L P : Type*} [Lattice L] [Preorder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : f x < f (x ⊓ y) → f (x ⊔ y) ≤ f y := by
  rcases h with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact fun hlt ↦ absurd hlt (lt_irrefl _)
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    exact le_of_lt

private lemma isQ4_of_comparable {L P : Type*} [Lattice L] [LinearOrder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y) := by
  rcases h with hxy | hyx
  · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy]
    exact (min_le_right _ _).trans (le_max_left _ _)
  · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]
    exact (min_le_left _ _).trans (le_max_left _ _)

private lemma finset_fin2_cases (X : Finset (Fin 2)) :
    X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inr (Or.inl ?_)
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inl ?_
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]

private lemma finset_fin2_pair_cases (X Y : Finset (Fin 2)) :
    X ⊆ Y ∨ Y ⊆ X ∨ (X = {0} ∧ Y = {1}) ∨ (X = {1} ∧ Y = {0}) := by
  rcases finset_fin2_cases X with rfl | rfl | rfl | rfl <;>
    rcases finset_fin2_cases Y with rfl | rfl | rfl | rfl
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Finset.Subset.refl _)

private lemma finset_fin2_inter_zero_one : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
private lemma finset_fin2_union_zero_one : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
private lemma finset_fin2_inter_one_zero : ({1} : Finset (Fin 2)) ⊓ {0} = ∅ := by decide
private lemma finset_fin2_union_one_zero : ({1} : Finset (Fin 2)) ⊔ {0} = {0, 1} := by decide

private def finsetFin2Table (a b c d : ℤ) (X : Finset (Fin 2)) : ℤ :=
  if (0 : Fin 2) ∈ X then (if (1 : Fin 2) ∈ X then d else b)
  else (if (1 : Fin 2) ∈ X then c else a)

private lemma finsetFin2Table_empty (a b c d : ℤ) : finsetFin2Table a b c d ∅ = a := rfl
private lemma finsetFin2Table_zero (a b c d : ℤ) : finsetFin2Table a b c d {0} = b := by
  simp [finsetFin2Table]
private lemma finsetFin2Table_one (a b c d : ℤ) : finsetFin2Table a b c d {1} = c := by
  simp [finsetFin2Table]
private lemma finsetFin2Table_univ (a b c d : ℤ) : finsetFin2Table a b c d {0, 1} = d := by
  simp [finsetFin2Table]

private lemma forall_finsetFin2Table_iff (a b c d : ℤ) {R S : ℤ → ℤ → Prop}
    (hcomp : ∀ {X Y : Finset (Fin 2)}, X ⊆ Y ∨ Y ⊆ X →
      R (finsetFin2Table a b c d X) (finsetFin2Table a b c d (X ⊓ Y)) →
      S (finsetFin2Table a b c d (X ⊔ Y)) (finsetFin2Table a b c d Y)) :
    (∀ X Y : Finset (Fin 2),
      R (finsetFin2Table a b c d X) (finsetFin2Table a b c d (X ⊓ Y)) →
      S (finsetFin2Table a b c d (X ⊔ Y)) (finsetFin2Table a b c d Y)) ↔
      (R b a → S d c) ∧ (R c a → S d b) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ X Y ↦ ?_⟩
  · have h01 := h {0} {1}
    simp only [finset_fin2_inter_zero_one, finset_fin2_union_zero_one,
      finsetFin2Table_empty, finsetFin2Table_zero, finsetFin2Table_one,
      finsetFin2Table_univ] at h01
    exact h01
  · have h10 := h {1} {0}
    simp only [finset_fin2_inter_one_zero, finset_fin2_union_one_zero,
      finsetFin2Table_empty, finsetFin2Table_zero, finsetFin2Table_one,
      finsetFin2Table_univ] at h10
    exact h10
  · rcases finset_fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcomp (Or.inl hXY)
    · exact hcomp (Or.inr hYX)
    · simp only [finset_fin2_inter_zero_one, finset_fin2_union_zero_one,
        finsetFin2Table_empty, finsetFin2Table_zero, finsetFin2Table_one,
        finsetFin2Table_univ]
      exact h1
    · simp only [finset_fin2_inter_one_zero, finset_fin2_union_one_zero,
        finsetFin2Table_empty, finsetFin2Table_zero, finsetFin2Table_one,
        finsetFin2Table_univ]
      exact h2

private lemma isQ1_finsetFin2Table_iff (a b c d : ℤ) :
    IsQ1Submodular (finsetFin2Table a b c d) ↔ (b ≤ a → d ≤ c) ∧ (c ≤ a → d ≤ b) :=
  forall_finsetFin2Table_iff a b c d isQ1_of_comparable

private lemma isQ2_finsetFin2Table_iff (a b c d : ℤ) :
    IsQ2Submodular (finsetFin2Table a b c d) ↔ (b < a → d < c) ∧ (c < a → d < b) :=
  forall_finsetFin2Table_iff a b c d isQ2_of_comparable

private lemma isQ3_finsetFin2Table_iff (a b c d : ℤ) :
    IsQ3Submodular (finsetFin2Table a b c d) ↔ (b < a → d ≤ c) ∧ (c < a → d ≤ b) :=
  forall_finsetFin2Table_iff a b c d isQ3_of_comparable

private lemma isQ4_finsetFin2Table_iff (a b c d : ℤ) :
    IsQ4Submodular (finsetFin2Table a b c d) ↔ min d a ≤ max b c := by
  refine ⟨fun h ↦ ?_, fun h X Y ↦ ?_⟩
  · have h01 := h {0} {1}
    simp only [finset_fin2_inter_zero_one, finset_fin2_union_zero_one,
      finsetFin2Table_empty, finsetFin2Table_zero, finsetFin2Table_one,
      finsetFin2Table_univ] at h01
    exact h01
  · rcases finset_fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact isQ4_of_comparable (Or.inl hXY)
    · exact isQ4_of_comparable (Or.inr hYX)
    · simp only [finset_fin2_inter_zero_one, finset_fin2_union_zero_one,
        finsetFin2Table_empty, finsetFin2Table_zero, finsetFin2Table_one,
        finsetFin2Table_univ]
      exact h
    · simp only [finset_fin2_inter_one_zero, finset_fin2_union_one_zero,
        finsetFin2Table_empty, finsetFin2Table_zero, finsetFin2Table_one,
        finsetFin2Table_univ, max_comm]
      exact h

/-- Concrete injective set function on `Finset (Fin 2) → ℤ` taking values
`∅ ↦ 1`, `{0} ↦ 0`, `{1} ↦ 2`, `{0, 1} ↦ 3`. It is `(Q4)`-submodular and injective, yet
fails `(Q3)`-submodularity. -/
def strictQ4WitnessFinTwo (X : Finset (Fin 2)) : ℤ :=
  if (0 : Fin 2) ∈ X then (if (1 : Fin 2) ∈ X then 3 else 0)
  else (if (1 : Fin 2) ∈ X then 2 else 1)

/-- Value of `strictQ4WitnessFinTwo` on `∅`. -/
@[simp, grind =]
lemma strictQ4WitnessFinTwo_empty : strictQ4WitnessFinTwo ∅ = 1 := rfl

/-- Value of `strictQ4WitnessFinTwo` on `{0}`. -/
@[simp, grind =]
lemma strictQ4WitnessFinTwo_singleton_zero : strictQ4WitnessFinTwo {0} = 0 := by
  simp [strictQ4WitnessFinTwo]

/-- Value of `strictQ4WitnessFinTwo` on `{1}`. -/
@[simp, grind =]
lemma strictQ4WitnessFinTwo_singleton_one : strictQ4WitnessFinTwo {1} = 2 := by
  simp [strictQ4WitnessFinTwo]

/-- Value of `strictQ4WitnessFinTwo` on `{0, 1}`. -/
@[simp, grind =]
lemma strictQ4WitnessFinTwo_univ : strictQ4WitnessFinTwo {0, 1} = 3 := by
  simp [strictQ4WitnessFinTwo]

/-- `strictQ4WitnessFinTwo` is injective on `Finset (Fin 2)`. -/
theorem strictQ4WitnessFinTwo_injective : Function.Injective strictQ4WitnessFinTwo := by
  intro X Y hXY
  rcases finset_fin2_cases X with rfl | rfl | rfl | rfl <;>
    rcases finset_fin2_cases Y with rfl | rfl | rfl | rfl <;>
    simp at hXY ⊢

/-- `strictQ4WitnessFinTwo` is `(Q4)`-submodular. -/
theorem isQ4Submodular_strictQ4WitnessFinTwo : IsQ4Submodular strictQ4WitnessFinTwo := by
  change IsQ4Submodular (finsetFin2Table 1 0 2 3)
  rw [isQ4_finsetFin2Table_iff]
  omega

/-- `strictQ4WitnessFinTwo` satisfies the strict chain
`f {0} < f ({0} ∩ {1}) < f {1} < f ({0} ∪ {1})`. -/
theorem strictQ4WitnessFinTwo_chain :
    strictQ4WitnessFinTwo {0} < strictQ4WitnessFinTwo ({0} ∩ {1}) ∧
      strictQ4WitnessFinTwo ({0} ∩ {1}) < strictQ4WitnessFinTwo {1} ∧
      strictQ4WitnessFinTwo {1} < strictQ4WitnessFinTwo ({0} ∪ {1}) := by
  have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
  have hunion : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
  rw [hinter, hunion]
  simp

/-- `strictQ4WitnessFinTwo` is not `(Q3)`-submodular. -/
theorem not_isQ3Submodular_strictQ4WitnessFinTwo : ¬ IsQ3Submodular strictQ4WitnessFinTwo := by
  intro h
  have hpair := not_isQ3Submodular_of_chain_witness (f := strictQ4WitnessFinTwo)
    (x := {0}) (y := {1}) strictQ4WitnessFinTwo_chain
  exact hpair.2 (h {0} {1})

/-- There exists a `(Q1)`-submodular function on `Finset (Fin 2) → ℤ` that is not
`(Q2)`-submodular. -/
theorem exists_isQ1Submodular_not_isQ2Submodular :
    ∃ f : Finset (Fin 2) → ℤ, IsQ1Submodular f ∧ ¬ IsQ2Submodular f := by
  refine ⟨finsetFin2Table 1 0 2 2, ?_, ?_⟩
  · rw [isQ1_finsetFin2Table_iff]; omega
  · rw [isQ2_finsetFin2Table_iff]; omega

/-- There exists a `(Q2)`-submodular function on `Finset (Fin 2) → ℤ` that is not
`(Q1)`-submodular. -/
theorem exists_isQ2Submodular_not_isQ1Submodular :
    ∃ f : Finset (Fin 2) → ℤ, IsQ2Submodular f ∧ ¬ IsQ1Submodular f := by
  rcases exists_isQ1Submodular_not_isQ2Submodular with ⟨f, h1, hn2⟩
  refine ⟨fun X ↦ f Xᶜ, ?_, ?_⟩
  · exact (isQ1Submodular_iff_isQ2Submodular_compl f).mp h1
  · intro h1c
    exact hn2 ((isQ2Submodular_iff_isQ1Submodular_compl f).mpr h1c)

/-- `(Q1)`-submodularity is not self-dual under reversing the domain lattice `Lᵒᵈ`. -/
theorem not_self_dual_isQ1Submodular_orderDual :
    ∃ f : Finset (Fin 2) → ℤ, IsQ1Submodular f ∧ ¬ IsQ1Submodular (f ∘ OrderDual.ofDual) := by
  rcases exists_isQ1Submodular_not_isQ2Submodular with ⟨f, h1, hn2⟩
  exact ⟨f, h1, fun h1d ↦ hn2 ((isQ2Submodular_iff_isQ1Submodular_orderDual f).mpr h1d)⟩

/-- `(Q1)`-submodularity is not invariant under Boolean complementation. -/
theorem not_self_dual_isQ1Submodular_compl :
    ∃ f : Finset (Fin 2) → ℤ, IsQ1Submodular f ∧ ¬ IsQ1Submodular (fun X ↦ f Xᶜ) := by
  rcases exists_isQ1Submodular_not_isQ2Submodular with ⟨f, h1, hn2⟩
  exact ⟨f, h1, fun h1c ↦ hn2 ((isQ2Submodular_iff_isQ1Submodular_compl f).mpr h1c)⟩

/-- `(Q2)`-submodularity is not self-dual under reversing the domain lattice `Lᵒᵈ`. -/
theorem not_self_dual_isQ2Submodular_orderDual :
    ∃ f : Finset (Fin 2) → ℤ, IsQ2Submodular f ∧ ¬ IsQ2Submodular (f ∘ OrderDual.ofDual) := by
  rcases exists_isQ2Submodular_not_isQ1Submodular with ⟨f, h2, hn1⟩
  exact ⟨f, h2, fun h2d ↦ hn1 ((isQ1Submodular_iff_isQ2Submodular_orderDual f).mpr h2d)⟩

/-- `(Q2)`-submodularity is not invariant under Boolean complementation. -/
theorem not_self_dual_isQ2Submodular_compl :
    ∃ f : Finset (Fin 2) → ℤ, IsQ2Submodular f ∧ ¬ IsQ2Submodular (fun X ↦ f Xᶜ) := by
  rcases exists_isQ2Submodular_not_isQ1Submodular with ⟨f, h2, hn1⟩
  exact ⟨f, h2, fun h2c ↦ hn1 ((isQ1Submodular_iff_isQ2Submodular_compl f).mpr h2c)⟩

/-- There exists a `(Q3)`-submodular function on `Finset (Fin 2) → ℤ` that is neither
`(Q1)`-submodular nor `(Q2)`-submodular. -/
theorem exists_isQ3Submodular_not_isQ1Submodular_not_isQ2Submodular :
    ∃ f : Finset (Fin 2) → ℤ,
      IsQ3Submodular f ∧ ¬ IsQ1Submodular f ∧ ¬ IsQ2Submodular f := by
  refine ⟨finsetFin2Table 1 0 1 1, ?_, ?_, ?_⟩
  · rw [isQ3_finsetFin2Table_iff]; omega
  · rw [isQ1_finsetFin2Table_iff]; omega
  · rw [isQ2_finsetFin2Table_iff]; omega

/-- There exists an injective `(Q4)`-submodular function on `Finset (Fin 2) → ℤ` that is not
`(Q3)`-submodular. -/
theorem exists_isQ4Submodular_not_isQ3Submodular :
    ∃ f : Finset (Fin 2) → ℤ,
      Function.Injective f ∧ IsQ4Submodular f ∧ ¬ IsQ3Submodular f :=
  ⟨strictQ4WitnessFinTwo, strictQ4WitnessFinTwo_injective,
    isQ4Submodular_strictQ4WitnessFinTwo, not_isQ3Submodular_strictQ4WitnessFinTwo⟩

/-- There exists a set function `Finset (Fin 2) → ℤ` that fails `(Q4)`-submodularity. -/
theorem exists_not_isQ4Submodular : ∃ f : Finset (Fin 2) → ℤ, ¬ IsQ4Submodular f := by
  refine ⟨finsetFin2Table 2 0 1 3, ?_⟩
  rw [isQ4_finsetFin2Table_iff]
  omega

/-- A strictly monotone transformation of an ordinary submodular (even modular) set function on
`Finset (Fin 2) → ℤ` can be quasisubmodular without being ordinary submodular. -/
theorem exists_isQuasisubmodular_not_isSubmodular :
    ∃ f : Finset (Fin 2) → ℤ, IsQuasisubmodular f ∧ ¬ TauCeti.IsSubmodular f := by
  let c : Finset (Fin 2) → ℤ := fun X ↦ ∑ e ∈ X, (1 : ℤ)
  let g : ℤ → ℤ := fun t ↦ if t ≤ 1 then t else 3 * t
  have hc : TauCeti.IsSubmodular c := TauCeti.isSubmodular_finsetSum (fun _ ↦ (1 : ℤ))
  have hg : StrictMono g := by
    intro a b hab
    dsimp only [g]
    split_ifs <;> omega
  refine ⟨g ∘ c, (IsQuasisubmodular.of_isSubmodular hc).comp_strictMono hg, ?_⟩
  intro hsub
  have h01 := hsub.apply {0} {1}
  have hsum : ∀ X : Finset (Fin 2), c X = (X.card : ℤ) := fun X ↦ by simp [c]
  have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have hcard0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hcard1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hcarde : (∅ : Finset (Fin 2)).card = 0 := rfl
  simp only [Function.comp_apply, finset_fin2_union_zero_one, finset_fin2_inter_zero_one,
    hsum, hcard01, hcard0, hcard1, hcarde] at h01
  dsimp only [g] at h01
  split_ifs at h01 <;> omega

/-- Complete inclusion and strict-separation summary for the ordinal submodularity hierarchy:
`IsQuasisubmodular = (Q1) ∩ (Q2) ⊊ (Q1), (Q2) ⊊ (Q1) ∪ (Q2) ⊊ (Q3) ⊊ (Q4)` and
`TauCeti.IsSubmodular ⊊ IsQuasisubmodular`, with every region inhabited on `Finset (Fin 2) → ℤ`. -/
theorem figure1_hierarchy_and_strict_separations.{u, v} :
    (∀ {L : Type u} {P : Type v} [Lattice L] [LinearOrder P] (f : L → P),
      IsQuasisubmodular f → IsQ1Submodular f ∧ IsQ2Submodular f) ∧
    (∀ {L : Type u} {P : Type v} [Lattice L] [LinearOrder P] (f : L → P),
      IsQ1Submodular f → IsQ3Submodular f) ∧
    (∀ {L : Type u} {P : Type v} [Lattice L] [LinearOrder P] (f : L → P),
      IsQ2Submodular f → IsQ3Submodular f) ∧
    (∀ {L : Type u} {P : Type v} [Lattice L] [LinearOrder P] (f : L → P),
      IsQ3Submodular f → IsQ4Submodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ, IsQuasisubmodular f ∧ ¬ TauCeti.IsSubmodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ, IsQ1Submodular f ∧ ¬ IsQ2Submodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ, IsQ2Submodular f ∧ ¬ IsQ1Submodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ,
      IsQ3Submodular f ∧ ¬ IsQ1Submodular f ∧ ¬ IsQ2Submodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ,
      Function.Injective f ∧ IsQ4Submodular f ∧ ¬ IsQ3Submodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ, ¬ IsQ4Submodular f) :=
  ⟨fun _ hf ↦ ⟨hf.isQ1Submodular, hf.isQ2Submodular⟩,
    fun _ hf ↦ hf.isQ3Submodular,
    fun _ hf ↦ hf.isQ3Submodular,
    fun _ hf ↦ hf.isQ4Submodular,
    exists_isQuasisubmodular_not_isSubmodular,
    exists_isQ1Submodular_not_isQ2Submodular,
    exists_isQ2Submodular_not_isQ1Submodular,
    exists_isQ3Submodular_not_isQ1Submodular_not_isQ2Submodular,
    exists_isQ4Submodular_not_isQ3Submodular,
    exists_not_isQ4Submodular⟩

/-- Concrete ordinary submodular function `x ↦ max (x 0) (x 1)` on the integer vector lattice
`Fin 2 → ℤ`. -/
def intVecMax (x : Fin 2 → ℤ) : ℤ :=
  max (x 0) (x 1)

/-- `intVecMax` is ordinary submodular on the integer vector lattice `Fin 2 → ℤ`. -/
theorem isSubmodular_intVecMax : TauCeti.IsSubmodular intVecMax := by
  rw [TauCeti.isSubmodular_def]
  intro x y
  simp only [intVecMax, pi_sup_apply, pi_inf_apply]
  omega

/-- `intVecMax` is quasisubmodular on the integer vector lattice `Fin 2 → ℤ`. -/
theorem isQuasisubmodular_intVecMax : IsQuasisubmodular intVecMax :=
  IsQuasisubmodular.of_isSubmodular isSubmodular_intVecMax

/-- Concrete quasisubmodular function on the integer vector lattice `Fin 2 → ℤ` obtained by a
strictly monotone transformation of the modular coordinate sum, which is not ordinary
submodular. -/
def intVecQuasiNonSubmod (x : Fin 2 → ℤ) : ℤ :=
  let s := x 0 + x 1
  if s ≤ 1 then s else 3 * s

/-- `intVecQuasiNonSubmod` is quasisubmodular on the integer vector lattice `Fin 2 → ℤ`. -/
theorem isQuasisubmodular_intVecQuasiNonSubmod : IsQuasisubmodular intVecQuasiNonSubmod := by
  let s : (Fin 2 → ℤ) → ℤ := fun x ↦ x 0 + x 1
  let g : ℤ → ℤ := fun t ↦ if t ≤ 1 then t else 3 * t
  have hs : TauCeti.IsSubmodular s := by
    rw [TauCeti.isSubmodular_def]
    intro x y
    simp only [s, pi_sup_apply, pi_inf_apply]
    omega
  have hg : StrictMono g := by
    intro a b hab
    dsimp only [g]
    split_ifs <;> omega
  exact (IsQuasisubmodular.of_isSubmodular hs).comp_strictMono hg

/-- `intVecQuasiNonSubmod` is not ordinary submodular on `Fin 2 → ℤ`. -/
theorem not_isSubmodular_intVecQuasiNonSubmod : ¬ TauCeti.IsSubmodular intVecQuasiNonSubmod := by
  intro h
  have hxy := h.apply ![1, 0] ![0, 1]
  have hsup : (![(1 : ℤ), 0] ⊔ ![0, 1]) = ![1, 1] := by
    ext i; revert i; rw [Fin.forall_fin_two]; decide
  have hinf : (![(1 : ℤ), 0] ⊓ ![0, 1]) = ![0, 0] := by
    ext i; revert i; rw [Fin.forall_fin_two]; decide
  rw [hsup, hinf] at hxy
  simp [intVecQuasiNonSubmod] at hxy

end Witnesses

end Papers.arxiv_2602_16203
