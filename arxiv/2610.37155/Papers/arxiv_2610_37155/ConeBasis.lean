module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengmao He, "The existence of the
   compatible lattice order on the complex field $\mathbb{C}$", arXiv:2610.37155,
   https://arxiv.org/abs/2610.37155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.Preorder.Finsupp

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Positive Cones, Coordinate Lattice Orders, and Finite Positive Basis Extensions

This module formalizes the foundational order-theoretic and linear-algebraic machinery from
Sections 2.1–2.2 and Section 3 of Zhengmao He, *"The existence of the compatible lattice order on
the complex field $\mathbb{C}$"* (`arXiv:2610.37155`):

1. **Positive cones and induced partial/ring orders**: given a positive cone $P \subseteq R$
   ($0 \in P$, $P + P \subseteq P$, $P \cap (-P) = \{0\}$), the induced partial order
   `conePartialOrder` ($x \le y \iff y - x \in P$), its subtype restriction
   `coneSubtypePartialOrder` on $P$, translation invariance `coneIsOrderedAddMonoid`, and under
   multiplicative closure $PP \subseteq P$ (and $1 \in P$) the ordered ring structures
   `conePosMulMono`, `coneMulPosMono`, and `coneIsOrderedRing`.
2. **Rational coordinate cones and coordinate lattice orders**: for a subset $B$ of a
   $\mathbb{Q}$-vector space $V$, the rational nonnegative cone `ratCone B` with closure,
   monotonicity, and linear-independence properties; for linearly independent $B$, the coordinate
   map `basisCoord` into finitely supported functions `B →₀ ℚ` and the coordinate nonnegativity
   criterion `mem_ratCone_iff_coord_nonneg`; for a $\mathbb{Q}$-basis $B$ of $V$, the coordinate
   lattice order `basisPartialOrder` and `basisLattice` with coordinatewise `max`/`min` formulas
   (`basisCoord_sup`, `basisCoord_inf`, `basis_sup_eq_sum`, `basis_inf_eq_sum`), plus the ordered
   ring structure `basisIsOrderedRing` and order-embedding of $\mathbb{Q}$ when $1 \in B$ and
   $BB \subseteq \mathrm{Cone}_{\mathbb{Q}}(B)$.
3. **Quotient basis extension**: if $B \subseteq V$ spans $V$ and is $k$-linearly independent, and
   the quotient images of a finite set $B'$ form a basis of $W / V$, then $B$ and $B'$ are
   disjoint and $B \cup B'$ is a $k$-basis of $W$ (`basis_union_of_quotient_basis`).
4. **Finite positive basis extension**: given $B \subseteq V$ spanning $V$ and $\mathbb{Q}$-linearly
   independent, a nonempty finite set $F \subseteq E$ with $W = V + \mathrm{span}_{\mathbb{Q}} F$,
   and a $\mathbb{Q}$-linear functional $\lambda : W \to \mathbb{Q}$ vanishing on $V$ and equal to
   $1$ on $F$, there exists a finite set $B' \subseteq W$ such that $B$ and $B'$ are disjoint,
   $B \cup B'$ is a $\mathbb{Q}$-basis of $W$, $\lambda$ equals $1$ on $B'$,
   $F \subseteq P_{B \cup B'}$, and $P_{B \cup B'} \cap V = P_B$
   (`exists_finite_positive_basis_extension`).

## Main declarations

* `conePartialOrder`, `coneSubtypePartialOrder`, `coneIsOrderedAddMonoid`, `conePosMulMono`,
  `coneMulPosMono`, `coneIsOrderedRing`: partial orders and ordered ring structures induced by
  positive cones.
* `ratCone`, `basisCoord`, `mem_ratCone_iff_coord_nonneg`, `basisPartialOrder`, `basisLattice`,
  `basis_le_iff_coord`, `basisCoord_sup`, `basisCoord_inf`, `basis_sup_eq_sum`,
  `basis_inf_eq_sum`, `basisIsOrderedRing`, `rat_le_iff_of_one_mem`, `zero_lt_one_of_one_mem`:
  rational coordinate cones, coordinate evaluations, lattice operations, and ring compatibility.
* `basis_union_of_quotient_basis`: lifting a quotient basis to an ambient basis extension.
* `exists_finite_positive_basis_extension`: finite basis extension preserving old cone coordinates
  while placing finitely many hyperplane targets into the enlarged positive cone.

## Source correspondence

* `ordered_filed.tex`:
  - Section 2.1 (`\subsection{Positive cones and compatible lattice orders}`) —
    `conePartialOrder`, `coneIsOrderedAddMonoid`, `conePosMulMono`, `coneMulPosMono`,
    `coneIsOrderedRing`.
  - Section 2.2 (`\subsection{Rational bases and finite positive extensions}`) —
    `ratCone`, `basisCoord`, `mem_ratCone_iff_coord_nonneg`, `basisPartialOrder`, `basisLattice`,
    `basis_le_iff_coord`, `basisCoord_sup`, `basisCoord_inf`, `basis_sup_eq_sum`,
    `basis_inf_eq_sum`, `basisIsOrderedRing`, `rat_le_iff_of_one_mem`, `zero_lt_one_of_one_mem`.
  - Section 3, Lemma 3.1 — `coneSubtypePartialOrder`, `conePartialOrder`.
  - Section 3, Lemma 3.2 — `basis_union_of_quotient_basis`.
  - Section 3, Lemma 3.3 — `exists_finite_positive_basis_extension`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37155

section PositiveCone

/-- Partial order on an additive commutative group `R` induced by a positive cone `P`,
defined by `x ≤ y ↔ y - x ∈ P`. -/
@[instance_reducible]
def conePartialOrder {R : Type*} [AddCommGroup R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0) : PartialOrder R where
  le x y := y - x ∈ P
  le_refl x := by simpa using h0
  le_trans x y z hxy hyz := by
    simpa [sub_add_sub_cancel] using hadd (z - y) hyz (y - x) hxy
  le_antisymm x y hxy hyx :=
    (sub_eq_zero.mp (hneg (y - x) hxy (by simpa using hyx))).symm

/-- Definitional characterization of `≤` in `conePartialOrder`. -/
theorem conePartialOrder_le_iff {R : Type*} [AddCommGroup R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0) (x y : R) :
    (let _ := conePartialOrder P h0 hadd hneg; x ≤ y) ↔ y - x ∈ P :=
  Iff.rfl

/-- Characterization of nonnegativity `0 ≤ x` in `conePartialOrder`. -/
theorem conePartialOrder_nonneg_iff {R : Type*} [AddCommGroup R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0) (x : R) :
    (let _ := conePartialOrder P h0 hadd hneg; 0 ≤ x) ↔ x ∈ P := by
  change x - 0 ∈ P ↔ x ∈ P
  simp

/-- Characterization of strict inequality `<` in `conePartialOrder`. -/
theorem conePartialOrder_lt_iff {R : Type*} [AddCommGroup R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0) (x y : R) :
    (let _ := conePartialOrder P h0 hadd hneg; x < y) ↔ y - x ∈ P ∧ x ≠ y := by
  let _ := conePartialOrder P h0 hadd hneg
  exact lt_iff_le_and_ne

/-- Restriction of the cone-induced partial order to the positive cone `{x : R // x ∈ P}`. -/
@[instance_reducible]
def coneSubtypePartialOrder {R : Type*} [AddCommGroup R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0) : PartialOrder {x : R // x ∈ P} :=
  let _ := conePartialOrder P h0 hadd hneg
  inferInstance

/-- Characterization of `≤` in `coneSubtypePartialOrder`. -/
theorem coneSubtypePartialOrder_le_iff {R : Type*} [AddCommGroup R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0) (x y : {x : R // x ∈ P}) :
    (let _ := coneSubtypePartialOrder P h0 hadd hneg; x ≤ y) ↔ (y : R) - (x : R) ∈ P :=
  Iff.rfl

/-- Translation invariance of `conePartialOrder`. -/
theorem coneIsOrderedAddMonoid {R : Type*} [AddCommGroup R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0) :
    let _ := conePartialOrder P h0 hadd hneg
    IsOrderedAddMonoid R :=
  let _ := conePartialOrder P h0 hadd hneg
  { add_le_add_left := fun a b hab c ↦ by
      change b - a ∈ P at hab
      change (b + c) - (a + c) ∈ P
      simpa [add_sub_add_right_eq_sub] using hab
    add_le_add_right := fun a b hab c ↦ by
      change b - a ∈ P at hab
      change (c + b) - (c + a) ∈ P
      simpa [add_sub_add_left_eq_sub] using hab }

/-- Left multiplication by nonnegative elements preserves `conePartialOrder`. -/
theorem conePosMulMono {R : Type*} [Ring R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) :
    let _ := conePartialOrder P h0 hadd hneg
    PosMulMono R :=
  let _ := conePartialOrder P h0 hadd hneg
  { mul_le_mul_of_nonneg_left := fun a ha b c hbc ↦ by
      change a * c - a * b ∈ P
      rw [← mul_sub]
      have haP : a ∈ P := by simpa [conePartialOrder_nonneg_iff] using ha
      exact hmul a haP (c - b) hbc }

/-- Right multiplication by nonnegative elements preserves `conePartialOrder`. -/
theorem coneMulPosMono {R : Type*} [Ring R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) :
    let _ := conePartialOrder P h0 hadd hneg
    MulPosMono R :=
  let _ := conePartialOrder P h0 hadd hneg
  { mul_le_mul_of_nonneg_right := fun a ha b c hbc ↦ by
      change c * a - b * a ∈ P
      rw [← sub_mul]
      have haP : a ∈ P := by simpa [conePartialOrder_nonneg_iff] using ha
      exact hmul (c - b) hbc a haP }

/-- Ordered ring structure induced by a positive cone containing `1`. -/
theorem coneIsOrderedRing {R : Type*} [Ring R] (P : Set R)
    (h0 : (0 : R) ∈ P)
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hneg : ∀ x ∈ P, -x ∈ P → x = 0)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P)
    (h1 : (1 : R) ∈ P) :
    let _ := conePartialOrder P h0 hadd hneg
    IsOrderedRing R :=
  let _ := conePartialOrder P h0 hadd hneg
  have _ : IsOrderedAddMonoid R := coneIsOrderedAddMonoid P h0 hadd hneg
  have _ : ZeroLEOneClass R := ⟨by change (1 : R) - 0 ∈ P; simpa using h1⟩
  IsOrderedRing.of_mul_nonneg fun a b ha hb ↦ by
    change a * b - 0 ∈ P
    have haP : a ∈ P := by simpa [conePartialOrder_nonneg_iff] using ha
    have hbP : b ∈ P := by simpa [conePartialOrder_nonneg_iff] using hb
    simpa using hmul a haP b hbP

end PositiveCone

section RatCone

open Module

/-- Rational nonnegative cone generated by a subset `B` of a `ℚ`-vector space `V`. -/
def ratCone {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V) : Set V :=
  {x | ∃ (s : Finset B) (q : B → ℚ), (∀ b ∈ s, 0 ≤ q b) ∧ x = ∑ b ∈ s, q b • (b : V)}

/-- Definitional unfolding of `ratCone`. -/
theorem ratCone_def {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V) :
    ratCone B =
      {x | ∃ (s : Finset B) (q : B → ℚ), (∀ b ∈ s, 0 ≤ q b) ∧ x = ∑ b ∈ s, q b • (b : V)} :=
  rfl

/-- Membership characterization for `ratCone`. -/
theorem mem_ratCone_iff {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V} {x : V} :
    x ∈ ratCone B ↔
      ∃ (s : Finset B) (q : B → ℚ), (∀ b ∈ s, 0 ≤ q b) ∧ x = ∑ b ∈ s, q b • (b : V) :=
  Iff.rfl

/-- Zero belongs to `ratCone B`. -/
theorem zero_mem_ratCone {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V) :
    (0 : V) ∈ ratCone B :=
  ⟨∅, 0, by simp, by simp⟩

/-- `ratCone B` is closed under addition. -/
theorem add_mem_ratCone {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V) {x y : V}
    (hx : x ∈ ratCone B) (hy : y ∈ ratCone B) : x + y ∈ ratCone B := by
  classical
  obtain ⟨s₁, q₁, hq₁, rfl⟩ := hx
  obtain ⟨s₂, q₂, hq₂, rfl⟩ := hy
  refine ⟨s₁ ∪ s₂, fun b ↦ (if b ∈ s₁ then q₁ b else 0) + (if b ∈ s₂ then q₂ b else 0),
    fun b _ ↦ ?_, ?_⟩
  · apply add_nonneg
    · split_ifs with hb
      · exact hq₁ b hb
      · exact le_rfl
    · split_ifs with hb
      · exact hq₂ b hb
      · exact le_rfl
  · simp_rw [add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun b _ hb ↦ by simp [hb])]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp [hb]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun b _ hb ↦ by simp [hb])]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp [hb]

/-- `ratCone B` is closed under scaling by nonnegative rationals. -/
theorem smul_mem_ratCone {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V) {q : ℚ}
    (hq : 0 ≤ q) {x : V} (hx : x ∈ ratCone B) : q • x ∈ ratCone B := by
  obtain ⟨s, f, hf, rfl⟩ := hx
  refine ⟨s, fun b ↦ q * f b, fun b hb ↦ mul_nonneg hq (hf b hb), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_smul]

/-- Every element of `B` belongs to `ratCone B`. -/
theorem subset_ratCone {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V} {b : V}
    (hb : b ∈ B) : b ∈ ratCone B :=
  ⟨{⟨b, hb⟩}, fun _ ↦ 1, by simp, by simp⟩

/-- Monotonicity of `ratCone` with respect to set inclusion. -/
theorem ratCone_mono {V : Type*} [AddCommGroup V] [Module ℚ V] {B₁ B₂ : Set V}
    (hB : B₁ ⊆ B₂) : ratCone B₁ ⊆ ratCone B₂ := by
  classical
  rintro x ⟨s, q, hq, rfl⟩
  let f : B₁ ↪ B₂ := ⟨Set.inclusion hB, Set.inclusion_injective hB⟩
  refine ⟨s.map f, fun b ↦ if h : (b : V) ∈ B₁ then q ⟨b.1, h⟩ else 0, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_map.mp hb with ⟨b₁, hb₁, rfl⟩
    have hmem : (f b₁ : V) ∈ B₁ := b₁.2
    dsimp only
    rw [dite_eq_left hmem]
    exact hq b₁ hb₁
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    simp [f]

/-- `ratCone B` is contained in the `ℚ`-linear span of `B`. -/
theorem ratCone_subset_span {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V) :
    ratCone B ⊆ Submodule.span ℚ B := by
  rintro x ⟨s, q, _, rfl⟩
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span b.2)

/-- `ratCone B` is closed under finite sums. -/
theorem finset_sum_mem_ratCone {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V)
    {ι : Type*} (s : Finset ι) (f : ι → V) (hf : ∀ i ∈ s, f i ∈ ratCone B) :
    ∑ i ∈ s, f i ∈ ratCone B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_ratCone B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_ratCone B (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coordinate map sending an element of `Submodule.span ℚ B` to its finitely supported coordinate
function on a `ℚ`-linearly independent set `B`. -/
noncomputable def basisCoord {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) : Submodule.span ℚ B →ₗ[ℚ] (B →₀ ℚ) :=
  (Basis.span hB).repr.toLinearMap.comp
    (LinearEquiv.ofEq (Submodule.span ℚ (Set.range ((↑) : B → V))) (Submodule.span ℚ B)
      (by rw [Subtype.range_coe])).symm.toLinearMap

/-- Definitional unfolding of `basisCoord`. -/
theorem basisCoord_def {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) :
    basisCoord hB =
      (Basis.span hB).repr.toLinearMap.comp
        (LinearEquiv.ofEq (Submodule.span ℚ (Set.range ((↑) : B → V))) (Submodule.span ℚ B)
          (by rw [Subtype.range_coe])).symm.toLinearMap :=
  rfl

/-- Evaluating `basisCoord` on a basis element `b : B` at `b` gives `1`. -/
@[simp]
theorem basisCoord_self {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) (b : B)
    (hb : (b : V) ∈ Submodule.span ℚ B := Submodule.subset_span b.2) :
    basisCoord hB ⟨b.1, hb⟩ b = 1 := by
  have h : (LinearEquiv.ofEq (Submodule.span ℚ (Set.range ((↑) : B → V))) (Submodule.span ℚ B)
      (by rw [Subtype.range_coe])).symm ⟨b.1, hb⟩ = Basis.span hB b := by
    ext
    simp [Basis.span_apply]
  rw [basisCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    h, Basis.repr_self, Finsupp.single_eq_same]

/-- Evaluating `basisCoord` on a basis element `b₁ : B` at `b₂ ≠ b₁` gives `0`. -/
@[simp]
theorem basisCoord_ne {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) {b₁ b₂ : B} (hne : b₁ ≠ b₂)
    (hb₁ : (b₁ : V) ∈ Submodule.span ℚ B := Submodule.subset_span b₁.2) :
    basisCoord hB ⟨b₁.1, hb₁⟩ b₂ = 0 := by
  have h : (LinearEquiv.ofEq (Submodule.span ℚ (Set.range ((↑) : B → V))) (Submodule.span ℚ B)
      (by rw [Subtype.range_coe])).symm ⟨b₁.1, hb₁⟩ = Basis.span hB b₁ := by
    ext
    simp [Basis.span_apply]
  rw [basisCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    h, Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]

/-- Coordinate evaluation of a finite linear combination over `B` at an index in `s`. -/
theorem basisCoord_sum_of_mem {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) (s : Finset B) (q : B → ℚ) {b : B}
    (hb : b ∈ s)
    (hx : (∑ c ∈ s, q c • (c : V)) ∈ Submodule.span ℚ B :=
      Submodule.sum_mem _ fun c _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span c.2)) :
    basisCoord hB ⟨∑ c ∈ s, q c • (c : V), hx⟩ b = q b := by
  classical
  have hsub : (⟨∑ c ∈ s, q c • (c : V), hx⟩ : Submodule.span ℚ B) =
      ∑ c ∈ s, q c • (⟨c.1, Submodule.subset_span c.2⟩ : Submodule.span ℚ B) := by
    ext
    simp
  have happly : ∀ (t : Finset B) (f : B → (B →₀ ℚ)), (∑ c ∈ t, f c) b = ∑ c ∈ t, f c b := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha]
  rw [hsub, map_sum, happly]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [basisCoord_ne hB hcb]
  · intro hbn
    exact False.elim (hbn hb)

/-- Coordinate evaluation at `b : B` vanishes when `b` does not belong to the finite support `s`. -/
@[simp]
theorem basisCoord_eq_zero_of_notMem {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) {s : Finset B} (q : B → ℚ) {b : B}
    (hb : b ∉ s)
    (hx : (∑ c ∈ s, q c • (c : V)) ∈ Submodule.span ℚ B :=
      Submodule.sum_mem _ fun c _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span c.2)) :
    basisCoord hB ⟨∑ c ∈ s, q c • (c : V), hx⟩ b = 0 := by
  classical
  have hsub : (⟨∑ c ∈ s, q c • (c : V), hx⟩ : Submodule.span ℚ B) =
      ∑ c ∈ s, q c • (⟨c.1, Submodule.subset_span c.2⟩ : Submodule.span ℚ B) := by
    ext
    simp
  have happly : ∀ (t : Finset B) (f : B → (B →₀ ℚ)), (∑ c ∈ t, f c) b = ∑ c ∈ t, f c b := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha]
  rw [hsub, map_sum, happly]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero]
  intro c hc
  have hcb : c ≠ b := fun h ↦ hb (h ▸ hc)
  simp [basisCoord_ne hB hcb]

/-- Coordinate evaluation of a finite linear combination over `B`. -/
theorem basisCoord_sum {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) (s : Finset B) (q : B → ℚ) (b : B)
    (hx : (∑ c ∈ s, q c • (c : V)) ∈ Submodule.span ℚ B :=
      Submodule.sum_mem _ fun c _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span c.2)) :
    basisCoord hB ⟨∑ c ∈ s, q c • (c : V), hx⟩ b = if b ∈ s then q b else 0 := by
  split_ifs with hb
  · exact basisCoord_sum_of_mem hB s q hb hx
  · exact basisCoord_eq_zero_of_notMem hB q hb hx

/-- An element of `Submodule.span ℚ B` belongs to `ratCone B` if and only if all of its
`basisCoord` coordinates are nonnegative. -/
theorem mem_ratCone_iff_coord_nonneg {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) (x : Submodule.span ℚ B) :
    (x : V) ∈ ratCone B ↔ ∀ b : B, 0 ≤ basisCoord hB x b := by
  classical
  constructor
  · rintro ⟨s, q, hq, hxeq⟩ b
    have hsub : x = ⟨∑ c ∈ s, q c • (c : V),
        Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span c.2)⟩ :=
      Subtype.ext hxeq
    rw [hsub]
    by_cases hb : b ∈ s
    · rw [basisCoord_sum_of_mem hB s q hb]
      exact hq b hb
    · rw [basisCoord_eq_zero_of_notMem hB q hb]
  · intro hnonneg
    refine ⟨(basisCoord hB x).support, basisCoord hB x, fun b _ ↦ hnonneg b, ?_⟩
    have hrepr := congr_arg Subtype.val
      ((Basis.span hB).linearCombination_repr
        ((LinearEquiv.ofEq (Submodule.span ℚ (Set.range ((↑) : B → V))) (Submodule.span ℚ B)
          (by rw [Subtype.range_coe])).symm x))
    rw [Finsupp.linearCombination_apply] at hrepr
    symm
    simpa [basisCoord, Finsupp.sum, Basis.span_apply] using hrepr

/-- If `B` is `ℚ`-linearly independent, then `ratCone B ∩ (-ratCone B) = {0}`. -/
theorem neg_mem_ratCone_eq_zero {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB : LinearIndependent ℚ ((↑) : B → V)) {x : V}
    (hx : x ∈ ratCone B) (hnx : -x ∈ ratCone B) : x = 0 := by
  let x' : Submodule.span ℚ B := ⟨x, ratCone_subset_span B hx⟩
  have hnx' : ((-x' : Submodule.span ℚ B) : V) ∈ ratCone B := hnx
  have h1 := (mem_ratCone_iff_coord_nonneg hB x').mp hx
  have h2 := (mem_ratCone_iff_coord_nonneg hB (-x')).mp hnx'
  let e := LinearEquiv.ofEq (Submodule.span ℚ (Set.range ((↑) : B → V)))
    (Submodule.span ℚ B) (by rw [Subtype.range_coe])
  have hzero : e.symm x' = 0 := by
    apply (Basis.span hB).repr.injective
    ext b
    have hb1 : 0 ≤ basisCoord hB x' b := h1 b
    have hb2 : 0 ≤ -basisCoord hB x' b := by simpa using h2 b
    have hbeq : basisCoord hB x' b = 0 := le_antisymm (neg_nonneg.mp hb2) hb1
    simpa [basisCoord, e] using hbeq
  have hx0 : x' = 0 := by simpa using congr_arg e hzero
  exact congr_arg Subtype.val hx0

end RatCone

section BasisLattice

/-- Partial order on a `ℚ`-vector space `V` induced by `ratCone B` for a `ℚ`-linearly
independent subset `B`. -/
@[instance_reducible]
def basisPartialOrder {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V)) : PartialOrder V :=
  conePartialOrder (ratCone B) (zero_mem_ratCone B)
    (fun _ hx _ hy ↦ add_mem_ratCone B hx hy) (fun _ hx hnx ↦ neg_mem_ratCone_eq_zero hB_ind hx hnx)

/-- Characterization of `≤` in `basisPartialOrder`. -/
theorem basisPartialOrder_le_iff {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V)) (x y : V) :
    (let _ := basisPartialOrder hB_ind; x ≤ y) ↔ y - x ∈ ratCone B :=
  Iff.rfl

/-- Coordinatewise characterization of `≤` in `basisPartialOrder` when `B` spans `V`. -/
theorem basis_le_iff_coord {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) :
    (let _ := basisPartialOrder hB_ind; x ≤ y) ↔
      ∀ b : B, basisCoord hB_ind ⟨x, hB_span trivial⟩ b ≤
        basisCoord hB_ind ⟨y, hB_span trivial⟩ b := by
  have hsub : (⟨y - x, hB_span trivial⟩ : Submodule.span ℚ B) =
      ⟨y, hB_span trivial⟩ - ⟨x, hB_span trivial⟩ := rfl
  rw [basisPartialOrder_le_iff, mem_ratCone_iff_coord_nonneg hB_ind ⟨y - x, hB_span trivial⟩,
    hsub]
  simp [map_sub, sub_nonneg]

private theorem basisCoord_sup_sum {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) (b : B) :
    basisCoord hB_ind ⟨∑ c ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊔
        basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
      max (basisCoord hB_ind ⟨x, hB_span trivial⟩ c)
        (basisCoord hB_ind ⟨y, hB_span trivial⟩ c) • (c : V), hB_span trivial⟩ b =
      max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
        (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) := by
  classical
  by_cases hb : b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊔
      basisCoord hB_ind ⟨y, hB_span trivial⟩).support
  · exact basisCoord_sum_of_mem hB_ind _ _ hb
  · rw [basisCoord_eq_zero_of_notMem hB_ind _ hb]
    rw [Finsupp.notMem_support_iff, Finsupp.sup_apply] at hb
    exact hb.symm

private theorem basisCoord_inf_sum {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) (b : B) :
    basisCoord hB_ind ⟨∑ c ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊓
        basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
      min (basisCoord hB_ind ⟨x, hB_span trivial⟩ c)
        (basisCoord hB_ind ⟨y, hB_span trivial⟩ c) • (c : V), hB_span trivial⟩ b =
      min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
        (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) := by
  classical
  by_cases hb : b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊓
      basisCoord hB_ind ⟨y, hB_span trivial⟩).support
  · exact basisCoord_sum_of_mem hB_ind _ _ hb
  · rw [basisCoord_eq_zero_of_notMem hB_ind _ hb]
    rw [Finsupp.notMem_support_iff, Finsupp.inf_apply] at hb
    exact hb.symm

/-- Coordinate lattice structure on a `ℚ`-vector space `V` with `ℚ`-basis `B`. -/
@[instance_reducible]
noncomputable def basisLattice {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) : Lattice V :=
  let _ := basisPartialOrder hB_ind
  { sup := fun x y ↦
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊔
          basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : V)
    inf := fun x y ↦
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊓
          basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : V)
    le_sup_left := fun x y ↦ by
      rw [basis_le_iff_coord hB_ind hB_span]
      intro b
      rw [basisCoord_sup_sum]
      exact le_max_left _ _
    le_sup_right := fun x y ↦ by
      rw [basis_le_iff_coord hB_ind hB_span]
      intro b
      rw [basisCoord_sup_sum]
      exact le_max_right _ _
    sup_le := fun x y z hxz hyz ↦ by
      rw [basis_le_iff_coord hB_ind hB_span] at hxz hyz ⊢
      intro b
      rw [basisCoord_sup_sum]
      exact max_le (hxz b) (hyz b)
    inf_le_left := fun x y ↦ by
      rw [basis_le_iff_coord hB_ind hB_span]
      intro b
      rw [basisCoord_inf_sum]
      exact min_le_left _ _
    inf_le_right := fun x y ↦ by
      rw [basis_le_iff_coord hB_ind hB_span]
      intro b
      rw [basisCoord_inf_sum]
      exact min_le_right _ _
    le_inf := fun x y z hzx hzy ↦ by
      rw [basis_le_iff_coord hB_ind hB_span] at hzx hzy ⊢
      intro b
      rw [basisCoord_inf_sum]
      exact le_min (hzx b) (hzy b) }

/-- Coordinate formula for binary joins `x ⊔ y` in `basisLattice`. -/
@[simp]
theorem basisCoord_sup {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) (b : B) :
    basisCoord hB_ind ⟨(let _ := basisLattice hB_ind hB_span; x ⊔ y), hB_span trivial⟩ b =
      max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
        (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) := by
  exact basisCoord_sup_sum hB_ind hB_span x y b

/-- Coordinate formula for binary meets `x ⊓ y` in `basisLattice`. -/
@[simp]
theorem basisCoord_inf {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) (b : B) :
    basisCoord hB_ind ⟨(let _ := basisLattice hB_ind hB_span; x ⊓ y), hB_span trivial⟩ b =
      min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
        (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) := by
  exact basisCoord_inf_sum hB_ind hB_span x y b

/-- Basis expansion formula for binary joins `x ⊔ y` in `basisLattice`. -/
theorem basis_sup_eq_sum {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) :
    (let _ := basisLattice hB_ind hB_span; x ⊔ y) =
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊔
          basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : V) :=
  rfl

/-- Basis expansion formula for binary joins `x ⊔ y` over the union of coordinate supports. -/
theorem basis_sup_eq_sum_union {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    {B : Set V} (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) :
    (let _ := basisLattice hB_ind hB_span; x ⊔ y) =
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩).support ∪
          (basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        max (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : V) := by
  rw [basis_sup_eq_sum]
  refine Finset.sum_subset ?_ fun b _ hb ↦ ?_
  · intro b hb
    rw [Finsupp.mem_support_iff, Finsupp.sup_apply] at hb
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra hnot
    push Not at hnot
    exact hb (by simp [hnot.1, hnot.2])
  · rw [Finsupp.notMem_support_iff, Finsupp.sup_apply] at hb
    simp [hb]

/-- Basis expansion formula for binary meets `x ⊓ y` in `basisLattice`. -/
theorem basis_inf_eq_sum {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) :
    (let _ := basisLattice hB_ind hB_span; x ⊓ y) =
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩ ⊓
          basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : V) :=
  rfl

/-- Basis expansion formula for binary meets `x ⊓ y` over the union of coordinate supports. -/
theorem basis_inf_eq_sum_union {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    {B : Set V} (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (hB_span : ⊤ ≤ Submodule.span ℚ B) (x y : V) :
    (let _ := basisLattice hB_ind hB_span; x ⊓ y) =
      ∑ b ∈ (basisCoord hB_ind ⟨x, hB_span trivial⟩).support ∪
          (basisCoord hB_ind ⟨y, hB_span trivial⟩).support,
        min (basisCoord hB_ind ⟨x, hB_span trivial⟩ b)
          (basisCoord hB_ind ⟨y, hB_span trivial⟩ b) • (b : V) := by
  rw [basis_inf_eq_sum]
  refine Finset.sum_subset ?_ fun b _ hb ↦ ?_
  · intro b hb
    rw [Finsupp.mem_support_iff, Finsupp.inf_apply] at hb
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra hnot
    push Not at hnot
    exact hb (by simp [hnot.1, hnot.2])
  · rw [Finsupp.notMem_support_iff, Finsupp.inf_apply] at hb
    simp [hb]

/-- Multiplicative closure of `ratCone B` when pairwise products of elements of `B` lie in
`ratCone B`. -/
theorem mul_mem_ratCone {V : Type*} [CommRing V] [Algebra ℚ V] {B : Set V}
    (hmul : ∀ b ∈ B, ∀ c ∈ B, b * c ∈ ratCone B) {x y : V}
    (hx : x ∈ ratCone B) (hy : y ∈ ratCone B) : x * y ∈ ratCone B := by
  obtain ⟨s₁, q₁, hq₁, rfl⟩ := hx
  obtain ⟨s₂, q₂, hq₂, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine finset_sum_mem_ratCone B s₁ _ fun b hb ↦ finset_sum_mem_ratCone B s₂ _ fun c hc ↦ ?_
  rw [smul_mul_smul_comm]
  exact smul_mem_ratCone B (mul_nonneg (hq₁ b hb) (hq₂ c hc)) (hmul b.1 b.2 c.1 c.2)

/-- Ordered ring structure on a `ℚ`-algebra `V` induced by a `ℚ`-linearly independent set `B`
containing `1` whose pairwise products lie in `ratCone B`. -/
theorem basisIsOrderedRing {V : Type*} [CommRing V] [Algebra ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V))
    (h1 : (1 : V) ∈ B)
    (hmul : ∀ b ∈ B, ∀ c ∈ B, b * c ∈ ratCone B) :
    let _ := basisPartialOrder hB_ind
    IsOrderedRing V :=
  coneIsOrderedRing (ratCone B) (zero_mem_ratCone B)
    (fun _ hx _ hy ↦ add_mem_ratCone B hx hy) (fun _ hx hnx ↦ neg_mem_ratCone_eq_zero hB_ind hx hnx)
    (fun _ hx _ hy ↦ mul_mem_ratCone hmul hx hy) (subset_ratCone h1)

/-- When `1 ∈ B`, the cone order on `V` restricts to the usual order on `ℚ` via `algebraMap`. -/
theorem algebraMap_le_iff_of_one_mem {V : Type*} [CommRing V] [Algebra ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V)) (h1 : (1 : V) ∈ B) (p q : ℚ) :
    (let _ := basisPartialOrder hB_ind; algebraMap ℚ V p ≤ algebraMap ℚ V q) ↔ p ≤ q := by
  rw [basisPartialOrder_le_iff, ← map_sub, Algebra.algebraMap_eq_smul_one]
  let b₁ : B := ⟨1, h1⟩
  have hmem : ((q - p) • (1 : V)) ∈ Submodule.span ℚ B :=
    Submodule.smul_mem _ _ (Submodule.subset_span h1)
  rw [mem_ratCone_iff_coord_nonneg hB_ind ⟨(q - p) • (1 : V), hmem⟩]
  have hsmul : (⟨(q - p) • (1 : V), hmem⟩ : Submodule.span ℚ B) =
      (q - p) • ⟨b₁.1, Submodule.subset_span b₁.2⟩ := rfl
  simp only [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h
    have hb₁ := h b₁
    rw [basisCoord_self] at hb₁
    linarith
  · intro hpq b
    rcases eq_or_ne b₁ b with rfl | hne
    · rw [basisCoord_self]
      linarith
    · rw [basisCoord_ne hB_ind hne]
      simp

/-- When `V` is a field over `ℚ` and `1 ∈ B`, the cone order restricts to the usual order on
`ℚ`. -/
theorem rat_le_iff_of_one_mem {V : Type*} [Field V] [Algebra ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V)) (h1 : (1 : V) ∈ B) (p q : ℚ) :
    (let _ := basisPartialOrder hB_ind; (p : V) ≤ (q : V)) ↔ p ≤ q := by
  have hcast : ∀ r : ℚ, (r : V) = algebraMap ℚ V r := fun r ↦ by
    have hden : ((r.den : ℕ) : V) ≠ 0 := by
      intro h0
      have h1' : (1 : V) = 0 := by
        calc (1 : V) = algebraMap ℚ V 1 := (map_one _).symm
          _ = algebraMap ℚ V ((r.den : ℚ) * (r.den : ℚ)⁻¹) := by
            rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr r.den_nz)]
          _ = ((r.den : ℕ) : V) * algebraMap ℚ V (r.den : ℚ)⁻¹ := by
            rw [map_mul, map_natCast]
          _ = 0 := by rw [h0, zero_mul]
      exact one_ne_zero h1'
    rw [Rat.cast_def]
    symm
    apply eq_div_of_mul_eq hden
    calc algebraMap ℚ V r * ((r.den : ℕ) : V)
        = algebraMap ℚ V r * algebraMap ℚ V (r.den : ℚ) := by rw [map_natCast]
      _ = algebraMap ℚ V (r * (r.den : ℚ)) := (map_mul _ _ _).symm
      _ = algebraMap ℚ V (r.num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (r.num : V) := map_intCast _ _
  rw [hcast p, hcast q]
  exact algebraMap_le_iff_of_one_mem hB_ind h1 p q

/-- When `1 ∈ B`, `0 < 1` in `basisPartialOrder`. -/
theorem zero_lt_one_of_one_mem {V : Type*} [CommRing V] [Algebra ℚ V] {B : Set V}
    (hB_ind : LinearIndependent ℚ ((↑) : B → V)) (h1 : (1 : V) ∈ B) :
    let _ := basisPartialOrder hB_ind
    (0 : V) < 1 := by
  let _ := basisPartialOrder hB_ind
  refine lt_of_le_of_ne ?_ (hB_ind.ne_zero ⟨1, h1⟩).symm
  change (1 : V) - 0 ∈ ratCone B
  simpa using subset_ratCone h1

end BasisLattice

section BasisExtension

open Module

/-- If `B` is a basis of a submodule `V ≤ W` and the quotient images of a finite set `B'` form a
basis of `W ⧸ V`, then `B` and `B'` are disjoint and `B ∪ B'` is a basis of `W`. -/
theorem basis_union_of_quotient_basis {k W : Type*} [DivisionRing k] [AddCommGroup W] [Module k W]
    (V : Submodule k W) (B : Set W)
    (hBV : B ⊆ (V : Set W))
    (hB_ind : LinearIndependent k ((↑) : B → W))
    (hB_span : (V : Set W) ⊆ Submodule.span k B)
    (B' : Finset W)
    (hQ_ind : LinearIndependent k (fun b : B' ↦ (Submodule.Quotient.mk b.1 : W ⧸ V)))
    (hQ_span :
      ⊤ ≤ Submodule.span k (Set.range fun b : B' ↦ (Submodule.Quotient.mk b.1 : W ⧸ V))) :
    Disjoint B (B' : Set W) ∧
      LinearIndependent k ((↑) : (B ∪ (B' : Set W) : Set W) → W) ∧
      ⊤ ≤ Submodule.span k (B ∪ (B' : Set W) : Set W) := by
  classical
  have hdisj : Disjoint B (B' : Set W) := by
    refine Set.disjoint_left.mpr fun x hxB hxB' ↦ ?_
    exact hQ_ind.ne_zero ⟨x, hxB'⟩ ((Submodule.Quotient.mk_eq_zero V).mpr (hBV hxB))
  refine ⟨hdisj, ?_, ?_⟩
  · have hB'_ind : LinearIndependent k (fun b : B' ↦ b.1) :=
      hQ_ind.of_comp V.mkQ
    have hrangeB : Set.range ((↑) : B → W) = B := Subtype.range_coe
    have hrangeB' : Set.range (fun b : B' ↦ b.1) = (B' : Set W) := by
      ext x
      simp
    have hker : Disjoint (Submodule.span k (B' : Set W)) V := by
      have hQ_comp : LinearIndependent k (V.mkQ ∘ fun b : B' ↦ b.1) := hQ_ind
      have h := Submodule.range_ker_disjoint hQ_comp
      rw [hrangeB', Submodule.ker_mkQ] at h
      exact h
    have hspan_disj : Disjoint (Submodule.span k (Set.range ((↑) : B → W)))
        (Submodule.span k (Set.range fun b : B' ↦ b.1)) := by
      rw [hrangeB, hrangeB']
      exact Disjoint.mono_left (Submodule.span_le.mpr hBV) hker.symm
    let f_inj : (B ∪ (B' : Set W) : Set W) → B ⊕ B' := fun x ↦
      if hx : (x : W) ∈ B then Sum.inl ⟨x.1, hx⟩
      else Sum.inr ⟨x.1, (x.2).resolve_left hx⟩
    have hf_inj : Function.Injective f_inj := by
      intro x y hxy
      dsimp only [f_inj] at hxy
      by_cases hx : (x : W) ∈ B <;> by_cases hy : (y : W) ∈ B
      · rw [dite_eq_left hx, dite_eq_left hy] at hxy
        exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj hxy))
      · rw [dite_eq_left hx, dite_eq_right hy] at hxy
        cases hxy
      · rw [dite_eq_right hx, dite_eq_left hy] at hxy
        cases hxy
      · rw [dite_eq_right hx, dite_eq_right hy] at hxy
        exact Subtype.ext (Subtype.mk.inj (Sum.inr.inj hxy))
    have hcomp : ((↑) : (B ∪ (B' : Set W) : Set W) → W) =
        Sum.elim ((↑) : B → W) (fun b : B' ↦ b.1) ∘ f_inj := by
      ext x
      dsimp only [Function.comp_apply, f_inj]
      split_ifs <;> rfl
    rw [hcomp]
    exact (LinearIndependent.sum_type hB_ind hB'_ind hspan_disj).comp f_inj hf_inj
  · intro w _
    have hwQ : (Submodule.Quotient.mk w : W ⧸ V) ∈
        Submodule.span k (Set.range fun b : B' ↦ (Submodule.Quotient.mk b.1 : W ⧸ V)) :=
      hQ_span trivial
    have hrange : (Set.range fun b : B' ↦ (Submodule.Quotient.mk b.1 : W ⧸ V)) =
        V.mkQ '' (B' : Set W) := by
      ext y
      simp
    rw [hrange, ← Submodule.map_span] at hwQ
    rcases Submodule.mem_map.mp hwQ with ⟨u, hu, huw⟩
    have hwuV : w - u ∈ V := by
      rw [← Submodule.Quotient.mk_eq_zero V, Submodule.Quotient.mk_sub]
      have huw' : V.mkQ u = V.mkQ w := huw
      change V.mkQ w - V.mkQ u = 0
      rw [huw', sub_self]
    have hwu_span : w - u ∈ Submodule.span k (B ∪ (B' : Set W) : Set W) :=
      Submodule.span_mono Set.subset_union_left (hB_span hwuV)
    have hu_span : u ∈ Submodule.span k (B ∪ (B' : Set W) : Set W) :=
      Submodule.span_mono Set.subset_union_right hu
    simpa using Submodule.add_mem _ hwu_span hu_span

private theorem exists_subset_quotient_basis {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V W : Submodule ℚ E) (F : Finset E)
    (hFW : ∀ e ∈ F, e ∈ W)
    (hsup : ∀ w ∈ W, w ∈ V ⊔ Submodule.span ℚ (F : Set E)) :
    ∃ (E₀ : Finset E) (hE₀F : E₀ ⊆ F),
      LinearIndependent ℚ (fun e : E₀ ↦
        (Submodule.Quotient.mk ⟨e.1, hFW e.1 (hE₀F e.2)⟩ : W ⧸ V.comap W.subtype)) ∧
      ⊤ ≤ Submodule.span ℚ (Set.range fun e : E₀ ↦
        (Submodule.Quotient.mk ⟨e.1, hFW e.1 (hE₀F e.2)⟩ : W ⧸ V.comap W.subtype)) := by
  classical
  let V_W : Submodule ℚ W := V.comap W.subtype
  let q : E → W ⧸ V_W := fun e ↦
    if h : e ∈ W then Submodule.Quotient.mk ⟨e, h⟩ else 0
  have hclaim : ∀ S : Finset E, ∃ E₀ : Finset E, E₀ ⊆ S ∧
      LinearIndepOn ℚ q (E₀ : Set E) ∧
      Submodule.span ℚ (q '' (S : Set E)) ≤ Submodule.span ℚ (q '' (E₀ : Set E)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨∅, Finset.Subset.refl _, ?_, le_rfl⟩
      rw [Finset.coe_empty]
      exact linearIndepOn_empty ℚ q
    | @insert a S ha ih =>
      obtain ⟨E₀, hE₀S, h_ind, h_span⟩ := ih
      by_cases hmem : q a ∈ Submodule.span ℚ (q '' (E₀ : Set E))
      · refine ⟨E₀, Finset.Subset.trans hE₀S (Finset.subset_insert a S), h_ind, ?_⟩
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_le, Set.insert_subset_iff]
        exact ⟨hmem, Submodule.span_le.mp h_span⟩
      · refine ⟨insert a E₀, Finset.insert_subset_insert a hE₀S, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact h_ind.insert hmem
        · rw [Finset.coe_insert, Set.image_insert_eq, Finset.coe_insert, Set.image_insert_eq,
            Submodule.span_le, Set.insert_subset_iff]
          exact ⟨Submodule.subset_span (Set.mem_insert _ _),
            Submodule.span_le.mp
              (le_trans h_span (Submodule.span_mono (Set.subset_insert _ _)))⟩
  obtain ⟨E₀, hE₀F, h_ind, h_span⟩ := hclaim F
  have hq_eq : ∀ (e : E) (he : e ∈ F),
      q e = Submodule.Quotient.mk ⟨e, hFW e he⟩ :=
    fun e he ↦ dite_eq_left (hFW e he)
  refine ⟨E₀, hE₀F, ?_, ?_⟩
  · have hfun : (fun e : E₀ ↦
        (Submodule.Quotient.mk ⟨e.1, hFW e.1 (hE₀F e.2)⟩ : W ⧸ V_W)) = fun e : E₀ ↦ q e.1 := by
      ext e
      exact (hq_eq e.1 (hE₀F e.2)).symm
    rw [hfun]
    exact h_ind.comp (fun e : E₀ ↦ ⟨e.1, e.2⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  · intro x _
    rcases x with ⟨w, hwW⟩
    rcases Submodule.mem_sup.mp (hsup w hwW) with ⟨v, hvV, u, huF, hvu⟩
    have hvW : v ∈ W := by
      have hvw : v = w - u := eq_sub_of_add_eq hvu
      rw [hvw]
      exact W.sub_mem hwW (Submodule.span_le.mpr hFW huF)
    have huW : u ∈ W := Submodule.span_le.mpr hFW huF
    have hw_eq : (⟨w, hwW⟩ : W) = ⟨v, hvW⟩ + ⟨u, huW⟩ := Subtype.ext hvu.symm
    have hv_zero : (Submodule.Quotient.mk ⟨v, hvW⟩ : W ⧸ V_W) = 0 :=
      (Submodule.Quotient.mk_eq_zero V_W).mpr hvV
    have hu_mem : ∀ u' : E, u' ∈ Submodule.span ℚ (F : Set E) → ∀ hu'W : u' ∈ W,
        (Submodule.Quotient.mk ⟨u', hu'W⟩ : W ⧸ V_W) ∈ Submodule.span ℚ (q '' (F : Set E)) := by
      intro u' hu'F
      induction hu'F using Submodule.span_induction with
      | mem y hy =>
        intro hyW
        have hmk : (Submodule.Quotient.mk ⟨y, hyW⟩ : W ⧸ V_W) = q y := (hq_eq y hy).symm
        rw [hmk]
        exact Submodule.subset_span (Set.mem_image_of_mem q hy)
      | zero =>
        intro h0W
        have hmk : (⟨0, h0W⟩ : W) = 0 := rfl
        rw [hmk, Submodule.Quotient.mk_zero]
        exact Submodule.zero_mem _
      | add y z hy hz ihy ihz =>
        intro hyzW
        have hyW : y ∈ W := Submodule.span_le.mpr hFW hy
        have hzW : z ∈ W := Submodule.span_le.mpr hFW hz
        have hmk : (⟨y + z, hyzW⟩ : W) = ⟨y, hyW⟩ + ⟨z, hzW⟩ := rfl
        rw [hmk, Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ (ihy hyW) (ihz hzW)
      | smul r y hy ihy =>
        intro hryW
        have hyW : y ∈ W := Submodule.span_le.mpr hFW hy
        have hmk : (⟨r • y, hryW⟩ : W) = r • ⟨y, hyW⟩ := rfl
        rw [hmk, Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem _ _ (ihy hyW)
    have hq_mem : (Submodule.Quotient.mk ⟨w, hwW⟩ : W ⧸ V_W) ∈
        Submodule.span ℚ (q '' (E₀ : Set E)) := by
      have hmk : (Submodule.Quotient.mk ⟨w, hwW⟩ : W ⧸ V_W) =
          Submodule.Quotient.mk ⟨u, huW⟩ := by
        rw [hw_eq, Submodule.Quotient.mk_add, hv_zero, zero_add]
      rw [hmk]
      exact h_span (hu_mem u huF huW)
    have hsub_span : Submodule.span ℚ (q '' (E₀ : Set E)) ≤
        Submodule.span ℚ (Set.range fun e : E₀ ↦
          (Submodule.Quotient.mk ⟨e.1, hFW e.1 (hE₀F e.2)⟩ : W ⧸ V_W)) := by
      rw [Submodule.span_le]
      rintro y ⟨e, he, rfl⟩
      rw [hq_eq e (hE₀F he)]
      exact Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
    exact hsub_span hq_mem

/-- Finite positive basis extension: given a `ℚ`-linearly independent basis `B` of `V`, a
nonempty finite set `F` with `W = V ⊔ span ℚ F`, and a `ℚ`-linear functional `lam : W →ₗ[ℚ] ℚ`
vanishing on `V` and equal to `1` on `F`, there exists a finite set `B' ⊆ W` disjoint from `B`
such that `B ∪ B'` is a `ℚ`-basis of `W`, `lam` equals `1` on `B'`, `F ⊆ ratCone (B ∪ B')`, and
`ratCone (B ∪ B') ∩ V = ratCone B`. -/
theorem exists_finite_positive_basis_extension {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (B : Set E)
    (hBV : B ⊆ (V : Set E))
    (hB_ind : LinearIndependent ℚ ((↑) : B → E))
    (hB_span : (V : Set E) ⊆ Submodule.span ℚ B)
    (F : Finset E)
    (hF : F.Nonempty)
    (W : Submodule ℚ E)
    (hW : W = V ⊔ Submodule.span ℚ (F : Set E))
    (lam : W →ₗ[ℚ] ℚ)
    (hlamV : ∀ v : V, lam ⟨v.1, hW ▸ Submodule.mem_sup_left v.2⟩ = 0)
    (hlamF : ∀ (f : E) (hf : f ∈ F),
      lam ⟨f, hW ▸ Submodule.mem_sup_right (Submodule.subset_span hf)⟩ = 1) :
    ∃ (B' : Finset E) (hB'W : (B' : Set E) ⊆ (W : Set E)),
      (Disjoint B (B' : Set E) ∧
        LinearIndependent ℚ ((↑) : (B ∪ (B' : Set E) : Set E) → E) ∧
        (W : Set E) ⊆ Submodule.span ℚ (B ∪ (B' : Set E) : Set E)) ∧
      (∀ b : B', lam ⟨b.1, hB'W b.2⟩ = 1) ∧
      ((F : Set E) ⊆ ratCone (B ∪ (B' : Set E) : Set E) ∧
        ratCone (B ∪ (B' : Set E) : Set E) ∩ (V : Set E) = ratCone B) := by
  classical
  let V_W : Submodule ℚ W := V.comap W.subtype
  have hFW : ∀ f ∈ F, f ∈ W := fun f hf ↦ hW ▸ Submodule.mem_sup_right (Submodule.subset_span hf)
  have hVW : ∀ v ∈ V, v ∈ W := fun v hv ↦ hW ▸ Submodule.mem_sup_left hv
  have hsup : ∀ w ∈ W, w ∈ V ⊔ Submodule.span ℚ (F : Set E) := fun w hw ↦ hW ▸ hw
  obtain ⟨E₀, hE₀F, h_eQ_ind, h_eQ_span⟩ := exists_subset_quotient_basis V W F hFW hsup
  let eQ : E₀ → W ⧸ V_W := fun e ↦ Submodule.Quotient.mk ⟨e.1, hFW e.1 (hE₀F e.2)⟩
  let bQ : Basis E₀ ℚ (W ⧸ V_W) := Basis.mk h_eQ_ind h_eQ_span
  have hbQ_apply : ∀ e : E₀, bQ e = eQ e := fun e ↦ Basis.mk_apply h_eQ_ind h_eQ_span e
  let k : E → E₀ → ℚ := fun a e ↦
    if ha : a ∈ F then bQ.repr (Submodule.Quotient.mk ⟨a, hFW a ha⟩) e else 0
  have hk_eq : ∀ (a : E) (ha : a ∈ F) (e : E₀),
      k a e = bQ.repr (Submodule.Quotient.mk ⟨a, hFW a ha⟩) e :=
    fun a ha e ↦ dite_eq_left ha
  let v_of : E → E := fun a ↦ a - ∑ e : E₀, k a e • e.1
  have hv_memV : ∀ a ∈ F, v_of a ∈ V := by
    intro a ha
    have hrepr := bQ.sum_repr (Submodule.Quotient.mk ⟨a, hFW a ha⟩)
    have hsum_q : (∑ e : E₀, k a e • eQ e) =
        (Submodule.Quotient.mk ⟨∑ e : E₀, k a e • e.1,
          W.sum_mem fun e _ ↦ W.smul_mem _ (hFW e.1 (hE₀F e.2))⟩ : W ⧸ V_W) := by
      change (∑ e : E₀, k a e • V_W.mkQ ⟨e.1, hFW e.1 (hE₀F e.2)⟩) =
        V_W.mkQ ⟨∑ e : E₀, k a e • e.1, W.sum_mem fun e _ ↦ W.smul_mem _ (hFW e.1 (hE₀F e.2))⟩
      simp_rw [← map_smul]
      rw [← map_sum]
      congr 1
      ext
      simp
    have hdiff : (⟨a, hFW a ha⟩ : W) -
        ⟨∑ e : E₀, k a e • e.1, W.sum_mem fun e _ ↦ W.smul_mem _ (hFW e.1 (hE₀F e.2))⟩ ∈
        V_W := by
      rw [← Submodule.Quotient.mk_eq_zero V_W, Submodule.Quotient.mk_sub, ← hsum_q]
      conv_lhs =>
        lhs
        rw [← hrepr]
      simp_rw [hbQ_apply, hk_eq a ha]
      exact sub_self _
    simpa [V_W, v_of] using hdiff
  have hk_sum : ∀ a ∈ F, ∑ e : E₀, k a e = 1 := by
    intro a ha
    have ha_eq : (⟨a, hFW a ha⟩ : W) = ⟨v_of a, hVW _ (hv_memV a ha)⟩ +
        ∑ e : E₀, k a e • ⟨e.1, hFW e.1 (hE₀F e.2)⟩ := by
      ext
      simp [v_of]
    have hlam_a := congr_arg lam ha_eq
    rw [hlamF a ha, map_add, hlamV ⟨v_of a, hv_memV a ha⟩, zero_add, map_sum] at hlam_a
    simp_rw [map_smul, smul_eq_mul] at hlam_a
    have h1 : ∀ e : E₀, lam ⟨e.1, hFW e.1 (hE₀F e.2)⟩ = 1 :=
      fun e ↦ hlamF e.1 (hE₀F e.2)
    simp_rw [h1, mul_one] at hlam_a
    exact hlam_a.symm
  have hE₀_ne : E₀.Nonempty := by
    by_contra hE₀_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hE₀_empty
    obtain ⟨a, ha⟩ := hF
    have h := hk_sum a ha
    have h0 : ∑ e : E₀, k a e = 0 := Finset.sum_eq_zero fun e _ ↦
      False.elim (by rw [hE₀_empty] at e; exact Finset.notMem_empty e.1 e.2)
    linarith
  let rowMax : E → ℚ := fun a ↦
    E₀.attach.sup' (Finset.attach_nonempty_iff.mpr hE₀_ne) fun e ↦ max 0 (-k a e)
  let M : ℚ := F.sup' hF rowMax
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨a₀, ha₀⟩ := hF
    obtain ⟨e₀, he₀⟩ := hE₀_ne
    have hle : max 0 (-k a₀ ⟨e₀, he₀⟩) ≤ M :=
      le_trans (Finset.le_sup' (fun e : E₀ ↦ max 0 (-k a₀ e)) (Finset.mem_attach E₀ ⟨e₀, he₀⟩))
        (Finset.le_sup' rowMax ha₀)
    exact le_trans (le_max_left 0 _) hle
  have hkM_nonneg : ∀ a ∈ F, ∀ e : E₀, 0 ≤ k a e + M := by
    intro a ha e
    have hle : max 0 (-k a e) ≤ M :=
      le_trans (Finset.le_sup' (fun e' : E₀ ↦ max 0 (-k a e')) (Finset.mem_attach E₀ e))
        (Finset.le_sup' rowMax ha)
    linarith [le_max_right (0 : ℚ) (-k a e)]
  let c : E → B →₀ ℚ := fun a ↦
    if ha : a ∈ F then basisCoord hB_ind ⟨v_of a, hB_span (hv_memV a ha)⟩ else 0
  let S_B : Finset B := F.biUnion (fun a ↦ (c a).support)
  let h_coeff : B → ℚ := fun b ↦ F.sup' hF (fun a ↦ max 0 (-c a b))
  let h : E := ∑ b ∈ S_B, h_coeff b • (b : E)
  have hh_cone : h ∈ ratCone B := by
    refine ⟨S_B, h_coeff, fun b _ ↦ ?_, rfl⟩
    obtain ⟨a₀, ha₀⟩ := hF
    exact le_trans (le_max_left 0 (-c a₀ b))
      (Finset.le_sup' (fun a ↦ max 0 (-c a b)) ha₀)
  have hhV : h ∈ V := Submodule.span_le.mpr hBV (ratCone_subset_span B hh_cone)
  have hvh_cone : ∀ a ∈ F, v_of a + h ∈ ratCone B := by
    intro a ha
    have hmem : v_of a + h ∈ Submodule.span ℚ B :=
      Submodule.add_mem _ (hB_span (hv_memV a ha)) (ratCone_subset_span B hh_cone)
    rw [mem_ratCone_iff_coord_nonneg hB_ind ⟨v_of a + h, hmem⟩]
    intro b
    have hsplit : (⟨v_of a + h, hmem⟩ : Submodule.span ℚ B) =
        ⟨v_of a, hB_span (hv_memV a ha)⟩ + ⟨h, ratCone_subset_span B hh_cone⟩ := rfl
    rw [hsplit, map_add, Finsupp.coe_add, Pi.add_apply]
    have hca : basisCoord hB_ind ⟨v_of a, hB_span (hv_memV a ha)⟩ b = c a b := by
      simp [c, ha]
    have hhb : basisCoord hB_ind ⟨h, ratCone_subset_span B hh_cone⟩ b = h_coeff b := by
      dsimp only [h]
      by_cases hb : b ∈ S_B
      · exact basisCoord_sum_of_mem hB_ind S_B h_coeff hb
      · rw [basisCoord_eq_zero_of_notMem hB_ind h_coeff hb]
        symm
        apply le_antisymm
        · refine Finset.sup'_le hF _ fun a' ha' ↦ ?_
          have hb_supp : b ∉ (c a').support :=
            fun hmem' ↦ hb (Finset.mem_biUnion.mpr ⟨a', ha', hmem'⟩)
          rw [Finsupp.notMem_support_iff.mp hb_supp]
          simp
        · obtain ⟨a₀, ha₀⟩ := hF
          exact le_trans (le_max_left 0 (-c a₀ b))
            (Finset.le_sup' (fun a' ↦ max 0 (-c a' b)) ha₀)
    rw [hca, hhb]
    have hle : max 0 (-c a b) ≤ h_coeff b :=
      Finset.le_sup' (fun a' ↦ max 0 (-c a' b)) ha
    linarith [le_max_right (0 : ℚ) (-c a b)]
  let n : ℕ := E₀.card
  let G : ℚ := 1 + (n : ℚ) * M
  have hG_pos : 0 < G := by positivity
  have hG_ne : G ≠ 0 := hG_pos.ne'
  let S_E : E := ∑ r ∈ E₀, r
  let b_fn : E → E := fun e ↦ G • e - M • S_E - h
  have hb_inj : Function.Injective b_fn := by
    intro e₁ e₂ heq
    have h1 : G • e₁ = G • e₂ := by
      have h' := sub_left_inj.mp heq
      exact sub_left_inj.mp h'
    exact smul_right_injective E hG_ne h1
  let B' : Finset E := E₀.image b_fn
  have hB'W : (B' : Set E) ⊆ (W : Set E) := by
    intro b hb
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨e, he, rfl⟩
    refine W.sub_mem (W.sub_mem (W.smul_mem _ (hFW e (hE₀F he)))
      (W.smul_mem _ (W.sum_mem fun r hr ↦ hFW r (hE₀F hr)))) (hVW h hhV)
  have hlamB' : ∀ b : B', lam ⟨b.1, hB'W b.2⟩ = 1 := by
    rintro ⟨b, hb⟩
    rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
    have hS_W : S_E ∈ W := W.sum_mem fun r hr ↦ hFW r (hE₀F hr)
    have hsplit : (⟨b_fn e, hB'W hb⟩ : W) =
        G • ⟨e, hFW e (hE₀F he)⟩ - M • ⟨S_E, hS_W⟩ - ⟨h, hVW h hhV⟩ := by
      ext
      simp [b_fn]
    rw [hsplit, map_sub, map_sub, map_smul, map_smul, hlamF e (hE₀F he),
      hlamV ⟨h, hhV⟩, smul_eq_mul, smul_eq_mul, mul_one, sub_zero]
    have hS_eq : (⟨S_E, hS_W⟩ : W) = ∑ r ∈ E₀.attach, ⟨r.1, hFW r.1 (hE₀F r.2)⟩ := by
      ext
      simpa [S_E] using (Finset.sum_attach E₀ (fun x ↦ x)).symm
    rw [hS_eq, map_sum]
    have h1 : ∀ r : {x // x ∈ E₀}, lam ⟨r.1, hFW r.1 (hE₀F r.2)⟩ = 1 :=
      fun r ↦ hlamF r.1 (hE₀F r.2)
    rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_const, Finset.card_attach,
      nsmul_eq_mul, mul_one]
    dsimp only [G, n]
    ring
  refine ⟨B', hB'W, ?_, hlamB', ?_, ?_⟩
  · -- Part (1): Disjointness, linear independence, and span via quotient basis in W
    let B_W : Set W := {w : W | (w : E) ∈ B}
    have hB_W_V : B_W ⊆ (V_W : Set W) := fun w hw ↦ hBV hw
    have hB_W_ind : LinearIndependent ℚ ((↑) : B_W → W) := by
      let f : B_W ↪ B := ⟨fun w ↦ ⟨w.1.1, w.2⟩,
        fun w₁ w₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
      exact (hB_ind.comp f f.injective).of_comp W.subtype
    have hB_W_span : (V_W : Set W) ⊆ Submodule.span ℚ B_W := by
      intro w hwV
      have hBW : Submodule.span ℚ B ≤ W := Submodule.span_le.mpr fun x hx ↦ hVW x (hBV hx)
      suffices ∀ u : E, u ∈ Submodule.span ℚ B → ∀ huW : u ∈ W,
          (⟨u, huW⟩ : W) ∈ Submodule.span ℚ B_W from this w.1 (hB_span hwV) w.2
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        intro hyW
        exact Submodule.subset_span (show (⟨y, hyW⟩ : W) ∈ B_W from hy)
      | zero =>
        intro h0W
        exact Submodule.zero_mem _
      | add y z hy hz ihy ihz =>
        intro hyzW
        exact Submodule.add_mem _ (ihy (hBW hy)) (ihz (hBW hz))
      | smul r y hy ihy =>
        intro hryW
        exact Submodule.smul_mem _ _ (ihy (hBW hy))
    let b_W : E₀ → W := fun e ↦ ⟨b_fn e.1, hB'W (Finset.mem_image_of_mem b_fn e.2)⟩
    have hbW_inj : Function.Injective b_W := fun e₁ e₂ h ↦
      Subtype.ext (hb_inj (congr_arg Subtype.val h))
    let B'_W : Finset W := Finset.univ.image b_W
    let e_to_B' : E₀ ≃ B'_W :=
      { toFun := fun e ↦ ⟨b_W e, Finset.mem_image_of_mem b_W (Finset.mem_univ e)⟩
        invFun := fun b ↦ (Finset.mem_image.mp b.2).choose
        left_inv := fun e ↦ hbW_inj
          (Finset.mem_image.mp (Finset.mem_image_of_mem b_W (Finset.mem_univ e))).choose_spec.2
        right_inv := fun b ↦ Subtype.ext (Finset.mem_image.mp b.2).choose_spec.2 }
    let q_b : E₀ → W ⧸ V_W := fun e ↦ Submodule.Quotient.mk (b_W e)
    have hqb_eq : ∀ e : E₀, q_b e = G • eQ e - M • ∑ r : E₀, eQ r := by
      intro e
      have hS_W : S_E ∈ W := W.sum_mem fun r hr ↦ hFW r (hE₀F hr)
      have hsplit : b_W e =
          G • ⟨e.1, hFW e.1 (hE₀F e.2)⟩ - M • ⟨S_E, hS_W⟩ - ⟨h, hVW h hhV⟩ := by
        ext
        simp [b_W, b_fn]
      have hh_zero : (Submodule.Quotient.mk ⟨h, hVW h hhV⟩ : W ⧸ V_W) = 0 :=
        (Submodule.Quotient.mk_eq_zero V_W).mpr hhV
      have hS_q : (Submodule.Quotient.mk ⟨S_E, hS_W⟩ : W ⧸ V_W) = ∑ r : E₀, eQ r := by
        have hS_eq : (⟨S_E, hS_W⟩ : W) = ∑ r ∈ E₀.attach, ⟨r.1, hFW r.1 (hE₀F r.2)⟩ := by
          ext
          simpa [S_E] using (Finset.sum_attach E₀ (fun x ↦ x)).symm
        rw [hS_eq]
        change V_W.mkQ (∑ r ∈ E₀.attach, ⟨r.1, hFW r.1 (hE₀F r.2)⟩) =
          ∑ r : E₀, V_W.mkQ ⟨r.1, hFW r.1 (hE₀F r.2)⟩
        rw [map_sum]
        rfl
      dsimp only [q_b]
      rw [hsplit, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hh_zero, sub_zero, hS_q]
    have hqb_sum : ∑ r : E₀, q_b r = ∑ r : E₀, eQ r := by
      simp_rw [hqb_eq, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← sub_smul]
      have hGM : G - M * (E₀.card : ℚ) = 1 := by
        dsimp only [G, n]
        ring
      rw [hGM, one_smul]
    have hqe_eq : ∀ e : E₀, eQ e = G⁻¹ • (q_b e + M • ∑ r : E₀, q_b r) := by
      intro e
      rw [hqb_sum, hqb_eq, sub_add_cancel, smul_smul, inv_mul_cancel₀ hG_ne, one_smul]
    have hQ'_ind : LinearIndependent ℚ (fun b : B'_W ↦ (Submodule.Quotient.mk b.1 : W ⧸ V_W)) := by
      have hqb_ind : LinearIndependent ℚ q_b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp_rw [hqb_eq, smul_sub, Finset.sum_sub_distrib, smul_smul] at hg
        have hsum_smul : (∑ x : E₀, (g x * M) • ∑ r : E₀, eQ r) =
            ∑ r : E₀, (M * ∑ x : E₀, g x) • eQ r := by
          rw [← Finset.sum_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_mul, mul_comm]
        rw [hsum_smul, ← Finset.sum_sub_distrib] at hg
        simp_rw [← sub_smul] at hg
        have hcoeff := (Fintype.linearIndependent_iff.mp h_eQ_ind) _ hg
        have hsum_g : ∑ x : E₀, g x = 0 := by
          have hsum_eq : ∑ e : E₀, (g e * G - M * ∑ x : E₀, g x) = 0 :=
            Finset.sum_eq_zero fun e _ ↦ hcoeff e
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum_eq
          have hfac : (G - (n : ℚ) * M) * ∑ x : E₀, g x = 0 := by
            dsimp only [n]
            linarith
          have hGM : G - (n : ℚ) * M = 1 := by
            dsimp only [G, n]
            ring
          rw [hGM, one_mul] at hfac
          exact hfac
        intro e
        have he := hcoeff e
        rw [hsum_g, mul_zero, sub_zero, mul_eq_zero] at he
        exact he.resolve_right hG_ne
      have hcomp : (fun b : B'_W ↦ (Submodule.Quotient.mk b.1 : W ⧸ V_W)) =
          q_b ∘ e_to_B'.symm := by
        ext b
        exact congr_arg Submodule.Quotient.mk (Finset.mem_image.mp b.2).choose_spec.2.symm
      rw [hcomp]
      exact hqb_ind.comp e_to_B'.symm e_to_B'.symm.injective
    have hQ'_span :
        ⊤ ≤ Submodule.span ℚ (Set.range fun b : B'_W ↦ (Submodule.Quotient.mk b.1 : W ⧸ V_W)) := by
      have hrange : (Set.range fun b : B'_W ↦ (Submodule.Quotient.mk b.1 : W ⧸ V_W)) =
          Set.range q_b := by
        ext y
        constructor
        · rintro ⟨b, rfl⟩
          refine ⟨e_to_B'.symm b, ?_⟩
          exact congr_arg Submodule.Quotient.mk (Finset.mem_image.mp b.2).choose_spec.2
        · rintro ⟨e, rfl⟩
          exact ⟨e_to_B' e, rfl⟩
      rw [hrange]
      refine le_trans h_eQ_span (Submodule.span_le.mpr ?_)
      rintro y ⟨e, rfl⟩
      change eQ e ∈ Submodule.span ℚ (Set.range q_b)
      rw [hqe_eq e]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨e, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ Submodule.subset_span ⟨r, rfl⟩)))
    obtain ⟨hdisj_W, hind_W, hspan_W⟩ :=
      basis_union_of_quotient_basis V_W B_W hB_W_V hB_W_ind hB_W_span B'_W hQ'_ind hQ'_span
    have himg_B : W.subtype '' B_W = B := by
      ext x
      exact ⟨fun ⟨w, hw, hx⟩ ↦ hx ▸ hw, fun hx ↦ ⟨⟨x, hVW x (hBV hx)⟩, hx, rfl⟩⟩
    have himg_B' : W.subtype '' (B'_W : Set W) = (B' : Set E) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨e, _, rfl⟩
        exact Finset.mem_image_of_mem b_fn e.2
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
        exact ⟨b_W ⟨e, he⟩, Finset.mem_image_of_mem b_W (Finset.mem_univ _), rfl⟩
    have himg_union : W.subtype '' (B_W ∪ (B'_W : Set W)) = B ∪ (B' : Set E) := by
      rw [Set.image_union, himg_B, himg_B']
    refine ⟨?_, ?_, ?_⟩
    · rw [← himg_B, ← himg_B']
      exact Disjoint.image hdisj_W (Submodule.subtype_injective W).injOn
        Set.subset_union_left Set.subset_union_right
    · let g_inj : (B ∪ (B' : Set E) : Set E) → (B_W ∪ (B'_W : Set W) : Set W) := fun x ↦
        ⟨⟨x.1, x.2.elim (fun hx ↦ hVW x.1 (hBV hx)) (fun hx ↦ hB'W hx)⟩,
          x.2.elim (fun hx ↦ Or.inl hx) (fun hx ↦ Or.inr (Finset.mem_image.mpr
            ⟨⟨(Finset.mem_image.mp hx).choose, (Finset.mem_image.mp hx).choose_spec.1⟩,
              Finset.mem_univ _, Subtype.ext (Finset.mem_image.mp hx).choose_spec.2⟩))⟩
      have hg_inj : Function.Injective g_inj := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        simp only [g_inj, Subtype.mk.injEq] at hxy
        exact Subtype.ext hxy
      exact (hind_W.map' W.subtype (Submodule.ker_subtype W)).comp g_inj hg_inj
    · intro x hxW
      have hx_span : (⟨x, hxW⟩ : W) ∈ Submodule.span ℚ (B_W ∪ (B'_W : Set W)) :=
        hspan_W trivial
      have hx_map : x ∈ Submodule.map W.subtype (Submodule.span ℚ (B_W ∪ (B'_W : Set W))) :=
        Submodule.mem_map.mpr ⟨⟨x, hxW⟩, hx_span, rfl⟩
      rwa [Submodule.map_span, himg_union] at hx_map
  · -- Part (3a): F ⊆ ratCone (B ∪ B')
    intro a ha
    have ha_decomp : a = (v_of a + h) +
        ∑ e : E₀, ((k a e + M) / G) • b_fn e.1 := by
      have hsum_b : (∑ e : E₀, ((k a e + M) / G) • b_fn e.1) =
          (∑ e : E₀, k a e • e.1) - h := by
        simp_rw [b_fn, smul_sub, Finset.sum_sub_distrib, smul_smul, div_mul_cancel₀ _ hG_ne]
        have hsum_coeff : ∑ e : E₀, (k a e + M) / G = 1 := by
          rw [← Finset.sum_div]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul, hk_sum a ha]
          exact div_self hG_ne
        have h1 : (∑ x : E₀, ((k a x + M) / G * M) • S_E) = M • S_E := by
          simp_rw [← smul_smul]
          rw [← Finset.sum_smul, hsum_coeff, one_smul]
        have h2 : (∑ x : E₀, ((k a x + M) / G) • h) = h := by
          rw [← Finset.sum_smul, hsum_coeff, one_smul]
        rw [h1, h2]
        simp_rw [add_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum]
        have hS_eq : ∑ x : E₀, x.1 = S_E := Finset.sum_attach E₀ (fun x ↦ x)
        rw [hS_eq]
        abel
      rw [hsum_b]
      dsimp only [v_of]
      abel
    rw [ha_decomp]
    refine add_mem_ratCone _ (ratCone_mono Set.subset_union_left (hvh_cone a ha)) ?_
    refine finset_sum_mem_ratCone _ Finset.univ _ fun e _ ↦ ?_
    refine smul_mem_ratCone _ (div_nonneg (hkM_nonneg a ha e) hG_pos.le) ?_
    exact subset_ratCone (Set.subset_union_right (Finset.mem_image_of_mem b_fn e.2))
  · -- Part (3b): ratCone (B ∪ B') ∩ V = ratCone B
    apply Set.Subset.antisymm
    · rintro v ⟨hv_cone, hvV⟩
      obtain ⟨s, q, hq, rfl⟩ := hv_cone
      have h_all_W : ∀ x : ↥(B ∪ (B' : Set E)), (x : E) ∈ W := by
        rintro ⟨x, hx | hx⟩
        · exact hVW x (hBV hx)
        · exact hB'W hx
      have hlam_zero : ∑ x ∈ s, q x * lam ⟨x.1, h_all_W x⟩ = 0 := by
        have hv_eq : (⟨∑ x ∈ s, q x • (x : E), hVW _ hvV⟩ : W) =
            ∑ x ∈ s, q x • ⟨x.1, h_all_W x⟩ := by
          ext
          simp
        have h0 := congr_arg lam hv_eq
        rw [hlamV ⟨_, hvV⟩, map_sum] at h0
        simp only [map_smul, smul_eq_mul] at h0
        exact h0.symm
      have hterm_nonneg : ∀ x ∈ s, 0 ≤ q x * lam ⟨x.1, h_all_W x⟩ := by
        intro x hx
        refine mul_nonneg (hq x hx) ?_
        rcases x.2 with hxB | hxB'
        · have hlam0 : lam ⟨x.1, h_all_W x⟩ = 0 := hlamV ⟨x.1, hBV hxB⟩
          rw [hlam0]
        · have hlam1 : lam ⟨x.1, h_all_W x⟩ = 1 := hlamB' ⟨x.1, hxB'⟩
          rw [hlam1]
          exact zero_le_one
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hlam_zero
      have hq_zero_of_notB : ∀ x ∈ s, (x : E) ∉ B → q x = 0 := by
        intro x hx hxnotB
        have hxB' : (x : E) ∈ (B' : Set E) := (x.2).resolve_left hxnotB
        have hlam1 : lam ⟨x.1, h_all_W x⟩ = 1 := hlamB' ⟨x.1, hxB'⟩
        have hz := hterm_zero x hx
        rwa [hlam1, mul_one] at hz
      let toB : {x : ↥(B ∪ (B' : Set E)) // (x : E) ∈ B} ↪ B :=
        ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x y h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
      let s_B : Finset B := (s.subtype (fun x : ↥(B ∪ (B' : Set E)) ↦ (x : E) ∈ B)).map toB
      refine ⟨s_B, fun b ↦ q ⟨b.1, Set.subset_union_left b.2⟩, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
        exact hq x.1 (Finset.mem_subtype.mp hx)
      · rw [Finset.sum_map]
        have hsub_sum : (∑ x ∈ s.subtype (fun x : ↥(B ∪ (B' : Set E)) ↦ (x : E) ∈ B),
            q ⟨(toB x).1, Set.subset_union_left (toB x).2⟩ • ((toB x).1 : E)) =
            ∑ x ∈ s, if (x : E) ∈ B then q x • (x : E) else 0 := by
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
            (fun x hx ↦ Finset.mem_subtype.mpr (Finset.mem_filter.mp hx).1)
            (fun x₁ _ x₂ _ h ↦ Subtype.mk.inj h)
            (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hx, x.2⟩, rfl⟩)
            (fun x _ ↦ rfl)
        rw [hsub_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        split_ifs with hxB
        · rfl
        · rw [hq_zero_of_notB x hx hxB, zero_smul]
    · exact Set.subset_inter (ratCone_mono Set.subset_union_left)
        (Set.Subset.trans (ratCone_subset_span B) (Submodule.span_le.mpr hBV))

end BasisExtension

end Papers.arxiv_2610_37155
