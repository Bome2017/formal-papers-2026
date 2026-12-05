module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Hoang Bien, Peter Vassilev Danchev,
   Mojtaba Ramezan-Nassab, "Generalized $t$-Fine and Quasi $t$-Fine Rings", arXiv:2609.19882,
   https://arxiv.org/abs/2609.19882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.CharP.Unipotent
public import PaperLib.RingTheory.Jacobson.Quotient
public import PaperLib.RingTheory.LocalRing.Noncommutative
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.SimpleRing.Defs

import Mathlib.Algebra.CharP.LocalRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.ZMod.LocalRing

/-!
# Generalized $t$-Fine Rings: Core Definitions and Preliminary Structure

Foundational subset predicates, ring classes, inclusion hierarchy, separating examples, and
preliminary structure theorems for generalized $t$-fine rings from Mai Hoang Bien, Peter Vassilev
Danchev, and Mojtaba Ramezan-Nassab, *Generalized $t$-Fine and Quasi $t$-Fine Rings*
(`arXiv:2609.19882`), proved under standard Lean axioms.

## Main declarations

* `torsionUnitSet`, `nilpotentSet`, `unipotentSet`, `IsFineElement`, `IsTFineElement`: canonical
  subsets $\mathcal{T}(R)$, $\mathrm{Nil}(R)$, $\mathfrak{u}(R) = 1 + \mathrm{Nil}(R)$ and fine /
  $t$-fine element predicates with Jacobson-radical avoidance and homomorphism/conjugation APIs.
* `IsFineRing`, `IsTFineRing`, `IsGeneralizedFineRing`, `IsGeneralizedTFineRing`, `IsNRRing`,
  `IsLocallyFiniteField`: core ring classes, automatic nontriviality, `IsFineRing.isSimpleRing`,
  inclusion instances, `isTFineRing_of_isGeneralizedTFineRing_of_isVonNeumannRegular`, and
  separating witnesses on `ZMod 2`, `ℚ`, `ZMod 4`, and `PowerSeries (ZMod 2)`.
* Subsection 2.1 structure theorems: `isTFineRing_iff_isGeneralizedTFineRing_and_jacobson_eq_bot`,
  `isGeneralizedTFineRing_iff_univ_eq_one_add_jacobson_union`,
  `ringChar_pos_of_isGeneralizedTFineRing`, `isOfFinOrder_unit_one_add_of_ringChar_pos`,
  `unipotentSet_subset_torsionUnitSet_of_isGeneralizedTFineRing`,
  `isLocalRing_center_and_isMulTorsion_units_of_isGeneralizedTFineRing`,
  `isNilpotent_of_mem_jacobson_of_one_add_mem_torsionUnitSet`,
  `nilpotentSet_subset_jacobson_of_isNRRing_of_isGeneralizedFineRing`,
  `isNilpotent_mem_jacobson_of_isNRRing_of_isGeneralizedTFineRing`, and
  `isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing`.

## Source correspondence
In `Generalized_t-Fine_Rings__final.tex`: Sections 1–2
(`\label{sec 2}`, lines 180–220, Definition 2.1, inclusion diagram, separating examples),
Subsection 2.1 (`\label{sec2}`, lines 235–380, Lemmas 2.2–2.4, Corollary 2.5, Lemmas 2.6–2.7,
Theorem 2.8), and locally finite fields (lines 435–437, 943, 1111–1113).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_19882

/-! ### Canonical subsets and elementwise decomposition predicates -/

section SubsetsAndElements

/-- The subset $\mathcal{T}(R)$ of underlying elements of units of finite multiplicative order. -/
def torsionUnitSet (R : Type*) [Ring R] : Set R := {x : R | ∃ u : Rˣ, IsOfFinOrder u ∧ (u : R) = x}
/-- Explicit set-builder definition of `torsionUnitSet`. -/
theorem torsionUnitSet_def (R : Type*) [Ring R] :
    torsionUnitSet R = {x : R | ∃ u : Rˣ, IsOfFinOrder u ∧ (u : R) = x} := by rfl
/-- The multiplicative identity $1 \in R$ belongs to `torsionUnitSet R`. -/
theorem one_mem_torsionUnitSet (R : Type*) [Ring R] : (1 : R) ∈ torsionUnitSet R :=
  ⟨1, IsOfFinOrder.one, rfl⟩
/-- The subset $\mathrm{Nil}(R)$ of nilpotent elements of an associative unital ring $R$. -/
def nilpotentSet (R : Type*) [Ring R] : Set R := {q : R | IsNilpotent q}
/-- Explicit set-builder definition of `nilpotentSet`. -/
theorem nilpotentSet_def (R : Type*) [Ring R] : nilpotentSet R = {q : R | IsNilpotent q} := by rfl
/-- Zero belongs to `nilpotentSet R`. -/
theorem zero_mem_nilpotentSet (R : Type*) [Ring R] : (0 : R) ∈ nilpotentSet R := IsNilpotent.zero
/-- The subset $\mathfrak{u}(R) = 1 + \mathrm{Nil}(R)$ of unipotent elements of a ring $R$. -/
def unipotentSet (R : Type*) [Ring R] : Set R := {x : R | ∃ q : R, IsNilpotent q ∧ 1 + q = x}
/-- Explicit set-builder definition of `unipotentSet`. -/
theorem unipotentSet_def (R : Type*) [Ring R] :
    unipotentSet R = {x : R | ∃ q : R, IsNilpotent q ∧ 1 + q = x} := by rfl
/-- The multiplicative identity $1 \in R$ belongs to `unipotentSet R`. -/
theorem one_mem_unipotentSet (R : Type*) [Ring R] : (1 : R) ∈ unipotentSet R :=
  ⟨0, IsNilpotent.zero, add_zero 1⟩
/-- An element $x$ of a ring $R$ is a *fine element* if $x = u + q$ with $u \in R^\times$ and
$q \in \mathrm{Nil}(R)$. -/
def IsFineElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∃ u : Rˣ, ∃ q : R, IsNilpotent q ∧ (u : R) + q = x
/-- An element $x$ of a ring $R$ is a *$t$-fine element* if $x = u + q$ for some torsion unit
$u \in \mathcal{T}(R)$ and nilpotent $q \in \mathrm{Nil}(R)$. -/
def IsTFineElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∃ u : Rˣ, IsOfFinOrder u ∧ ∃ q : R, IsNilpotent q ∧ (u : R) + q = x
/-- Every $t$-fine element is a fine element. -/
theorem IsTFineElement.isFineElement {R : Type*} [Ring R] {x : R} (hx : IsTFineElement x) :
    IsFineElement x := by obtain ⟨u, _, q, hq, h⟩ := hx; exact ⟨u, q, hq, h⟩
/-- In any ring $R$, $1$ is a $t$-fine element ($1 = 1 + 0$). -/
theorem isTFineElement_one (R : Type*) [Ring R] : IsTFineElement (1 : R) :=
  ⟨1, IsOfFinOrder.one, 0, IsNilpotent.zero, add_zero 1⟩
/-- In any ring $R$, $1$ is a fine element ($1 = 1 + 0$). -/
theorem isFineElement_one (R : Type*) [Ring R] : IsFineElement (1 : R) :=
  (isTFineElement_one R).isFineElement

variable {R S : Type*} [Ring R] [Ring S]

/-- Membership in `torsionUnitSet R` unfolds to existence of a finite-order unit coercing to $x$. -/
@[simp, grind =] theorem mem_torsionUnitSet_iff {x : R} :
    x ∈ torsionUnitSet R ↔ ∃ u : Rˣ, IsOfFinOrder u ∧ (u : R) = x := by rfl
private lemma isOfFinOrder_neg_unit {u : Rˣ} (hu : IsOfFinOrder u) : IsOfFinOrder (-u) := by
  have hneg1 : IsOfFinOrder (-1 : Rˣ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by ext; simp⟩
  simpa using (show Commute (-1 : Rˣ) u by ext; simp).isOfFinOrder_mul hneg1 hu
/-- Negation preserves membership in `torsionUnitSet R`. -/
theorem neg_mem_torsionUnitSet_iff {x : R} :
    -x ∈ torsionUnitSet R ↔ x ∈ torsionUnitSet R :=
  ⟨fun ⟨u, hu, hux⟩ ↦ ⟨-u, isOfFinOrder_neg_unit hu, by rw [Units.val_neg, hux, neg_neg]⟩,
   fun ⟨u, hu, hux⟩ ↦ ⟨-u, isOfFinOrder_neg_unit hu, by rw [Units.val_neg, hux]⟩⟩
/-- An element $q \in R$ belongs to `nilpotentSet R` if and only if `IsNilpotent q`. -/
@[simp, grind =] theorem mem_nilpotentSet_iff {q : R} : q ∈ nilpotentSet R ↔ IsNilpotent q := by rfl
/-- Negation preserves membership in `nilpotentSet R`. -/
theorem neg_mem_nilpotentSet_iff {q : R} :
    -q ∈ nilpotentSet R ↔ q ∈ nilpotentSet R := ⟨fun h ↦ neg_neg q ▸ h.neg, fun h ↦ h.neg⟩
/-- An element $x \in R$ belongs to `unipotentSet R` iff $x = 1 + q$ with $q$ nilpotent. -/
@[simp, grind =] theorem mem_unipotentSet_iff {x : R} :
    x ∈ unipotentSet R ↔ ∃ q : R, IsNilpotent q ∧ 1 + q = x := by rfl
/-- An element $x \in R$ belongs to `unipotentSet R` if and only if $x - 1$ is nilpotent. -/
theorem mem_unipotentSet_iff_isNilpotent_sub_one {x : R} :
    x ∈ unipotentSet R ↔ IsNilpotent (x - 1) :=
  ⟨fun ⟨q, hq, hqx⟩ ↦ by simpa [← hqx] using hq, fun hx ↦ ⟨x - 1, hx, add_sub_cancel 1 x⟩⟩
/-- Every unipotent element $x \in \mathfrak{u}(R)$ is a two-sided unit in $R$. -/
theorem unipotentSet_subset_isUnit {x : R} (hx : x ∈ unipotentSet R) : IsUnit x := by
  obtain ⟨q, hq, rfl⟩ := hx; exact hq.isUnit_one_add
/-- Explicit definition of `IsFineElement`. -/
theorem isFineElement_def (x : R) :
    IsFineElement x = (∃ u : Rˣ, ∃ q : R, IsNilpotent q ∧ (u : R) + q = x) := by rfl
/-- Defining equivalence for `IsFineElement`. -/
@[simp, grind =] theorem isFineElement_iff {x : R} :
    IsFineElement x ↔ ∃ u : Rˣ, ∃ q : R, IsNilpotent q ∧ (u : R) + q = x := by rfl
/-- Explicit definition of `IsTFineElement`. -/
theorem isTFineElement_def (x : R) :
    IsTFineElement x = (∃ u : Rˣ, IsOfFinOrder u ∧ ∃ q : R, IsNilpotent q ∧ (u : R) + q = x) := by
  rfl
/-- Defining equivalence for `IsTFineElement`. -/
@[simp, grind =] theorem isTFineElement_iff {x : R} :
    IsTFineElement x ↔ ∃ u : Rˣ, IsOfFinOrder u ∧ ∃ q : R, IsNilpotent q ∧ (u : R) + q = x := by
  rfl
/-- Equivalence between `IsTFineElement x` and decomposition over `torsionUnitSet` and
`nilpotentSet`. -/
theorem isTFineElement_iff_exists_mem {x : R} :
    IsTFineElement x ↔ ∃ u ∈ torsionUnitSet R, ∃ q ∈ nilpotentSet R, u + q = x :=
  ⟨fun ⟨u, hu, q, hq, h⟩ ↦ ⟨(u : R), ⟨u, hu, rfl⟩, q, hq, h⟩,
   fun ⟨_, ⟨u, hu, rfl⟩, q, hq, h⟩ ↦ ⟨u, hu, q, hq, h⟩⟩
/-- In any nontrivial ring $R$, no sum of a unit and a nilpotent element belongs to $\mathrm{J}(R)$:
$\mathcal{U}(R) + \mathrm{Nil}(R) \subseteq R \setminus \mathrm{J}(R)$. -/
theorem notMem_jacobson_of_isFineElement [Nontrivial R] {x : R} (hx : IsFineElement x) :
    x ∉ Ring.jacobson R := by
  obtain ⟨u, q, hq, rfl⟩ := hx; intro hxJ
  have hu1 : IsUnit (1 + (-((u⁻¹ : Rˣ) : R)) * ((u : R) + q)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxJ (-((u⁻¹ : Rˣ) : R))
  rw [show 1 + (-((u⁻¹ : Rˣ) : R)) * ((u : R) + q) = -(((u⁻¹ : Rˣ) : R) * q) by
    rw [neg_mul, mul_add, Units.inv_mul]; abel] at hu1
  have hq_eq : q = (-(u : R)) * (-(((u⁻¹ : Rˣ) : R) * q)) := by
    rw [neg_mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨n, hqn⟩ := hq
  exact not_isUnit_zero (hqn ▸ (hq_eq.symm ▸ ((-u : Rˣ).isUnit).mul hu1).pow n)
/-- In any nontrivial ring $R$, no $t$-fine element belongs to $\mathrm{J}(R)$. -/
theorem notMem_jacobson_of_isTFineElement [Nontrivial R] {x : R} (hx : IsTFineElement x) :
    x ∉ Ring.jacobson R := notMem_jacobson_of_isFineElement hx.isFineElement
/-- In any nontrivial ring $R$, every fine element is nonzero. -/
theorem ne_zero_of_isFineElement [Nontrivial R] {x : R} (hx : IsFineElement x) : x ≠ 0 := by
  rintro rfl; exact notMem_jacobson_of_isFineElement hx (Ring.jacobson R).zero_mem
/-- In any nontrivial ring $R$, every $t$-fine element is nonzero. -/
theorem ne_zero_of_isTFineElement [Nontrivial R] {x : R} (hx : IsTFineElement x) : x ≠ 0 :=
  ne_zero_of_isFineElement hx.isFineElement
/-- Unital ring homomorphisms preserve fine elements. -/
theorem IsFineElement.map (f : R →+* S) {x : R} (hx : IsFineElement x) : IsFineElement (f x) := by
  obtain ⟨u, q, hq, rfl⟩ := hx; exact ⟨Units.map f.toMonoidHom u, f q, hq.map f, by simp⟩
/-- Unital ring homomorphisms preserve $t$-fine elements. -/
theorem IsTFineElement.map (f : R →+* S) {x : R} (hx : IsTFineElement x) :
    IsTFineElement (f x) := by
  obtain ⟨u, hu, q, hq, rfl⟩ := hx
  exact ⟨Units.map f.toMonoidHom u, (Units.map f.toMonoidHom).isOfFinOrder hu, f q, hq.map f,
    by simp⟩
private def conjRingEquiv (w : Rˣ) : R ≃+* R where
  toFun x := (w : R) * x * ((w⁻¹ : Rˣ) : R)
  invFun x := ((w⁻¹ : Rˣ) : R) * x * (w : R)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by
    calc (w : R) * (x * y) * ((w⁻¹ : Rˣ) : R)
      _ = (w : R) * (x * (((w⁻¹ : Rˣ) : R) * ((w : R) * (y * ((w⁻¹ : Rˣ) : R))))) := by
          rw [← mul_assoc ((w⁻¹ : Rˣ) : R) (w : R), Units.inv_mul, one_mul, mul_assoc, mul_assoc]
      _ = ((w : R) * x * ((w⁻¹ : Rˣ) : R)) * ((w : R) * y * ((w⁻¹ : Rˣ) : R)) := by
          simp only [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
/-- Ring equivalences preserve and reflect fine elements. -/
theorem RingEquiv.isFineElement_iff (e : R ≃+* S) {x : R} :
    IsFineElement (e x) ↔ IsFineElement x :=
  ⟨fun h ↦ by simpa using h.map (e.symm : S →+* R), fun h ↦ h.map (e : R →+* S)⟩
/-- Ring equivalences preserve and reflect $t$-fine elements. -/
theorem RingEquiv.isTFineElement_iff (e : R ≃+* S) {x : R} :
    IsTFineElement (e x) ↔ IsTFineElement x :=
  ⟨fun h ↦ by simpa using h.map (e.symm : S →+* R), fun h ↦ h.map (e : R →+* S)⟩
/-- Conjugation $x \mapsto w x w^{-1}$ by any unit $w \in R^\times$ preserves fine elements. -/
theorem IsFineElement.conj (w : Rˣ) {x : R} (hx : IsFineElement x) :
    IsFineElement ((w : R) * x * ((w⁻¹ : Rˣ) : R)) := hx.map (conjRingEquiv w : R →+* R)
/-- Conjugation $x \mapsto w x w^{-1}$ by any unit $w \in R^\times$ preserves $t$-fine elements. -/
theorem IsTFineElement.conj (w : Rˣ) {x : R} (hx : IsTFineElement x) :
    IsTFineElement ((w : R) * x * ((w⁻¹ : Rˣ) : R)) := hx.map (conjRingEquiv w : R →+* R)

end SubsetsAndElements

/-! ### Ring classes, automatic nontriviality, and equivalence transfers -/

section RingClasses

/-- An associative unital ring $R$ is a *fine ring* (Călugăreanu–Lam) if
$R \setminus \{0\} = \mathcal{U}(R) + \mathrm{Nil}(R)$. -/
class IsFineRing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $R \setminus \{0\} = \mathcal{U}(R) + \mathrm{Nil}(R)$. -/
  setOf_ne_zero_eq : {x : R | x ≠ 0} = {x : R | IsFineElement x}
/-- An associative unital ring $R$ is a *$t$-fine ring* if
$R \setminus \{0\} = \mathcal{T}(R) + \mathrm{Nil}(R)$. -/
class IsTFineRing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $R \setminus \{0\} = \mathcal{T}(R) + \mathrm{Nil}(R)$. -/
  setOf_ne_zero_eq : {x : R | x ≠ 0} = {x : R | IsTFineElement x}
/-- An associative unital ring $R$ is a *generalized fine ring* (Zhou) if
$R \setminus \mathrm{J}(R) = \mathcal{U}(R) + \mathrm{Nil}(R)$. -/
class IsGeneralizedFineRing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $R \setminus \mathrm{J}(R) = \mathcal{U}(R) + \mathrm{Nil}(R)$. -/
  setOf_notMem_jacobson_eq : {x : R | x ∉ Ring.jacobson R} = {x : R | IsFineElement x}
/-- An associative unital ring $R$ is a *generalized $t$-fine ring* if
$R \setminus \mathrm{J}(R) = \mathcal{T}(R) + \mathrm{Nil}(R)$. -/
class IsGeneralizedTFineRing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $R \setminus \mathrm{J}(R) = \mathcal{T}(R) + \mathrm{Nil}(R)$. -/
  setOf_notMem_jacobson_eq : {x : R | x ∉ Ring.jacobson R} = {x : R | IsTFineElement x}
/-- An associative unital ring $R$ is an *NR ring* if $\mathrm{Nil}(R)$ forms an additive subgroup
of $R$. -/
class IsNRRing (R : Type*) [Ring R] : Prop where
  /-- Existence of an additive subgroup of $R$ whose carrier is $\mathrm{Nil}(R)$. -/
  addSubgroup_nilpotent : ∃ H : AddSubgroup R, (H : Set R) = {q : R | IsNilpotent q}
/-- A field $F$ is a *locally finite field* if every finite subset of $F$ generates a finite
subring of $F$. -/
class IsLocallyFiniteField (F : Type*) [Field F] : Prop where
  /-- Every finite subset of $F$ generates a finite subring. -/
  finite_subringClosure : ∀ S : Finset F, Finite (Subring.closure (S : Set F))
/-- Every fine ring is nontrivial since $1 = 1 + 0 \in R \setminus \{0\}$. -/
theorem IsFineRing.nontrivial (R : Type*) [Ring R] [IsFineRing R] : Nontrivial R := ⟨⟨1, 0, by
  change (1 : R) ∈ {x : R | x ≠ 0}; rw [IsFineRing.setOf_ne_zero_eq]; exact isFineElement_one R⟩⟩
/-- Every $t$-fine ring is nontrivial since $1 = 1 + 0 \in R \setminus \{0\}$. -/
theorem IsTFineRing.nontrivial (R : Type*) [Ring R] [IsTFineRing R] : Nontrivial R := ⟨⟨1, 0, by
  change (1 : R) ∈ {x : R | x ≠ 0}; rw [IsTFineRing.setOf_ne_zero_eq]; exact isTFineElement_one R⟩⟩
/-- Every generalized fine ring is nontrivial since $1 = 1 + 0 \notin \mathrm{J}(R)$. -/
instance IsGeneralizedFineRing.toNontrivial (R : Type*) [Ring R] [IsGeneralizedFineRing R] :
    Nontrivial R := by
  have h1 : (1 : R) ∈ {x : R | x ∉ Ring.jacobson R} := by
    rw [IsGeneralizedFineRing.setOf_notMem_jacobson_eq]; exact isFineElement_one R
  exact ⟨⟨1, 0, fun h10 ↦ h1 (h10 ▸ (Ring.jacobson R).zero_mem)⟩⟩
/-- Every generalized $t$-fine ring is nontrivial since $1 = 1 + 0 \notin \mathrm{J}(R)$. -/
theorem IsGeneralizedTFineRing.nontrivial (R : Type*) [Ring R] [IsGeneralizedTFineRing R] :
    Nontrivial R := by
  have h1 : (1 : R) ∈ {x : R | x ∉ Ring.jacobson R} := by
    rw [IsGeneralizedTFineRing.setOf_notMem_jacobson_eq]; exact isTFineElement_one R
  exact ⟨⟨1, 0, fun h10 ↦ h1 (h10 ▸ (Ring.jacobson R).zero_mem)⟩⟩

variable {R S : Type*} [Ring R] [Ring S]

/-- Characterization of `IsFineRing R` via `Nontrivial R` and decomposition of nonzero elements. -/
theorem isFineRing_iff : IsFineRing R ↔ Nontrivial R ∧ ∀ x : R, x ≠ 0 → IsFineElement x := by
  refine ⟨fun h ↦ ?_, fun ⟨hnt, h⟩ ↦ ⟨Set.ext fun x ↦ ⟨h x, ne_zero_of_isFineElement⟩⟩⟩
  have : IsFineRing R := h; refine ⟨IsFineRing.nontrivial R, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : R | y ≠ 0} := hx; rwa [IsFineRing.setOf_ne_zero_eq] at hx'
/-- Characterization of `IsTFineRing R` via `Nontrivial R` and $t$-fine decomposition of nonzero
elements. -/
theorem isTFineRing_iff : IsTFineRing R ↔ Nontrivial R ∧ ∀ x : R, x ≠ 0 → IsTFineElement x := by
  refine ⟨fun h ↦ ?_, fun ⟨hnt, h⟩ ↦ ⟨Set.ext fun x ↦ ⟨h x, ne_zero_of_isTFineElement⟩⟩⟩
  have : IsTFineRing R := h; refine ⟨IsTFineRing.nontrivial R, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : R | y ≠ 0} := hx; rwa [IsTFineRing.setOf_ne_zero_eq] at hx'
/-- Characterization of `IsGeneralizedFineRing R` via `Nontrivial R` and fine decomposition outside
`Ring.jacobson R`. -/
theorem isGeneralizedFineRing_iff :
    IsGeneralizedFineRing R ↔ Nontrivial R ∧ ∀ x : R, x ∉ Ring.jacobson R → IsFineElement x := by
  refine ⟨fun h ↦ ?_, fun ⟨hnt, h⟩ ↦ ⟨Set.ext fun x ↦ ⟨h x, notMem_jacobson_of_isFineElement⟩⟩⟩
  have : IsGeneralizedFineRing R := h; refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : R | y ∉ Ring.jacobson R} := hx
  rwa [IsGeneralizedFineRing.setOf_notMem_jacobson_eq] at hx'
/-- Characterization of `IsGeneralizedTFineRing R` via `Nontrivial R` and $t$-fine decomposition
outside `Ring.jacobson R`. -/
theorem isGeneralizedTFineRing_iff :
    IsGeneralizedTFineRing R ↔
      Nontrivial R ∧ ∀ x : R, x ∉ Ring.jacobson R → IsTFineElement x := by
  refine ⟨fun h ↦ ?_, fun ⟨hnt, h⟩ ↦ ⟨Set.ext fun x ↦ ⟨h x, notMem_jacobson_of_isTFineElement⟩⟩⟩
  have : IsGeneralizedTFineRing R := h
  refine ⟨IsGeneralizedTFineRing.nontrivial R, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : R | y ∉ Ring.jacobson R} := hx
  rwa [IsGeneralizedTFineRing.setOf_notMem_jacobson_eq] at hx'
/-- Additive closure characterization of `IsNRRing R`: $\mathrm{Nil}(R)$ forms an additive subgroup
if and only if it is closed under addition. -/
theorem isNRRing_iff :
    IsNRRing R ↔ ∀ ⦃a b : R⦄, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b) := by
  refine ⟨fun ⟨⟨H, hH⟩⟩ a b ha hb ↦ ?_, fun hadd ↦ ?_⟩
  · have haH : a ∈ H := by rwa [← SetLike.mem_coe, hH]
    have hbH : b ∈ H := by rwa [← SetLike.mem_coe, hH]
    have habH : a + b ∈ (H : Set R) := H.add_mem haH hbH
    rwa [hH] at habH
  · exact ⟨⟨{ carrier := {q : R | IsNilpotent q}, add_mem' := fun ha hb ↦ hadd ha hb,
              zero_mem' := IsNilpotent.zero, neg_mem' := fun ha ↦ ha.neg }, rfl⟩⟩
/-- In an NR ring $R$, the sum of two nilpotent elements is nilpotent. -/
theorem IsNRRing.add_isNilpotent [IsNRRing R] {a b : R} (ha : IsNilpotent a) (hb : IsNilpotent b) :
    IsNilpotent (a + b) := (isNRRing_iff (R := R)).mp inferInstance ha hb
/-- Every NI ring (`Ring.IsNI R`, where $\mathrm{Nil}(R)$ coincides with the upper nilradical) is
an NR ring. -/
instance IsNRRing.of_isNI [Ring.IsNI R] : IsNRRing R :=
  isNRRing_iff.mpr (Ring.isNI_iff_add_and_mul_mem.mp inferInstance).1
/-- Every commutative ring is an NR ring. -/
theorem IsNRRing.of_commRing (C : Type*) [CommRing C] : IsNRRing C := inferInstance
/-- Every reduced ring is an NR ring. -/
theorem IsNRRing.of_isReduced (A : Type*) [Ring A] [IsReduced A] : IsNRRing A := inferInstance

private lemma mem_jacobson_map_iff (e : R ≃+* S) {x : R} :
    e x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h y ↦ ?_, fun h z ↦ ?_⟩
  · have hu : IsUnit (e (1 + y * x)) := by simpa [map_add, map_mul] using h (e y)
    simpa using hu.map (e.symm : S →+* R)
  · simpa using (h (e.symm z)).map (e : R →+* S)
private lemma isFineRing_of_ringEquiv (e : R ≃+* S) (hR : IsFineRing R) : IsFineRing S := by
  obtain ⟨_, h⟩ := (isFineRing_iff (R := R)).mp hR
  refine isFineRing_iff.mpr ⟨(e.symm : S →+* R).domain_nontrivial, fun y hy ↦ ?_⟩
  simpa using (h (e.symm y) fun h0 ↦ hy (by simpa using congrArg e h0)).map (e : R →+* S)
private lemma isTFineRing_of_ringEquiv (e : R ≃+* S) (hR : IsTFineRing R) : IsTFineRing S := by
  obtain ⟨_, h⟩ := (isTFineRing_iff (R := R)).mp hR
  refine isTFineRing_iff.mpr ⟨(e.symm : S →+* R).domain_nontrivial, fun y hy ↦ ?_⟩
  simpa using (h (e.symm y) fun h0 ↦ hy (by simpa using congrArg e h0)).map (e : R →+* S)
private lemma isGeneralizedFineRing_of_ringEquiv (e : R ≃+* S) (hR : IsGeneralizedFineRing R) :
    IsGeneralizedFineRing S := by
  obtain ⟨_, h⟩ := (isGeneralizedFineRing_iff (R := R)).mp hR
  refine isGeneralizedFineRing_iff.mpr ⟨(e.symm : S →+* R).domain_nontrivial, fun y hy ↦ ?_⟩
  have hx : e.symm y ∉ Ring.jacobson R := fun hxJ ↦
    hy (by simpa using (mem_jacobson_map_iff e).mpr hxJ)
  simpa using (h (e.symm y) hx).map (e : R →+* S)
private lemma isGeneralizedTFineRing_of_ringEquiv (e : R ≃+* S) (hR : IsGeneralizedTFineRing R) :
    IsGeneralizedTFineRing S := by
  obtain ⟨_, h⟩ := (isGeneralizedTFineRing_iff (R := R)).mp hR
  refine isGeneralizedTFineRing_iff.mpr ⟨(e.symm : S →+* R).domain_nontrivial, fun y hy ↦ ?_⟩
  have hx : e.symm y ∉ Ring.jacobson R := fun hxJ ↦
    hy (by simpa using (mem_jacobson_map_iff e).mpr hxJ)
  simpa using (h (e.symm y) hx).map (e : R →+* S)
/-- Ring equivalences preserve and reflect `IsFineRing`. -/
theorem RingEquiv.isFineRing_iff (e : R ≃+* S) : IsFineRing R ↔ IsFineRing S :=
  ⟨isFineRing_of_ringEquiv e, isFineRing_of_ringEquiv e.symm⟩
/-- Ring equivalences preserve and reflect `IsTFineRing`. -/
theorem RingEquiv.isTFineRing_iff (e : R ≃+* S) : IsTFineRing R ↔ IsTFineRing S :=
  ⟨isTFineRing_of_ringEquiv e, isTFineRing_of_ringEquiv e.symm⟩
/-- Ring equivalences preserve and reflect `IsGeneralizedFineRing`. -/
theorem RingEquiv.isGeneralizedFineRing_iff (e : R ≃+* S) :
    IsGeneralizedFineRing R ↔ IsGeneralizedFineRing S :=
  ⟨isGeneralizedFineRing_of_ringEquiv e, isGeneralizedFineRing_of_ringEquiv e.symm⟩
/-- Ring equivalences preserve and reflect `IsGeneralizedTFineRing`. -/
theorem RingEquiv.isGeneralizedTFineRing_iff (e : R ≃+* S) :
    IsGeneralizedTFineRing R ↔ IsGeneralizedTFineRing S :=
  ⟨isGeneralizedTFineRing_of_ringEquiv e, isGeneralizedTFineRing_of_ringEquiv e.symm⟩
/-- Ring equivalences preserve and reflect `IsNRRing`. -/
theorem RingEquiv.isNRRing_iff (e : R ≃+* S) : IsNRRing R ↔ IsNRRing S := by
  rw [Papers.arxiv_2609_19882.isNRRing_iff (R := R),
    Papers.arxiv_2609_19882.isNRRing_iff (R := S)]
  refine ⟨fun h a b ha hb ↦ ?_, fun h a b ha hb ↦ ?_⟩
  · simpa [map_add] using
      (h (ha.map (e.symm : S →+* R)) (hb.map (e.symm : S →+* R))).map (e : R →+* S)
  · simpa [map_add] using
      (h (ha.map (e : R →+* S)) (hb.map (e : R →+* S))).map (e.symm : S →+* R)

end RingClasses

/-! ### Simplicity of fine rings, the inclusion diamond, and locally finite fields -/

section HierarchyAndLocallyFiniteFields

variable {R : Type*} [Ring R]

/-- **Călugăreanu–Lam simplicity**: every fine ring is a simple ring. -/
instance IsFineRing.isSimpleRing [IsFineRing R] : IsSimpleRing R := by
  have : Nontrivial R := IsFineRing.nontrivial R
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  obtain ⟨u, q, hq, rfl⟩ := (isFineRing_iff (R := R)).mp inferInstance |>.2 x hx0
  let π : R →+* I.ringCon.Quotient := I.ringCon.mk'
  have hπx : π ((u : R) + q) = 0 := by rwa [← TwoSidedIdeal.mem_ker, I.ker_ringCon_mk']
  have hπu : π (u : R) = -π q := eq_neg_of_add_eq_zero_left (by simpa [map_add] using hπx)
  obtain ⟨n, hqn⟩ := (hq.map π).neg
  obtain ⟨v, hv⟩ : IsUnit (0 : I.ringCon.Quotient) := hqn ▸ hπu ▸ (u.isUnit.map π).pow n
  have h1I : (1 : R) ∈ I := by
    rw [← I.ker_ringCon_mk', TwoSidedIdeal.mem_ker, map_one, ← v.val_inv, hv, zero_mul]
  exact I.one_mem_iff.mp h1I
/-- In any unital simple ring $R$, the Jacobson radical $\mathrm{J}(R)$ vanishes. -/
theorem jacobson_eq_bot_of_isSimpleRing [IsSimpleRing R] : Ring.jacobson R = ⊥ := by
  rcases eq_bot_or_eq_top (Ring.jacobson R).toTwoSided with hbot | htop
  · ext x; rw [← Ideal.mem_toTwoSided, hbot]; simp
  · exfalso
    have h1 : (1 : R) ∈ Ring.jacobson R :=
      Ideal.mem_toTwoSided.mp (htop ▸ TwoSidedIdeal.mem_top R)
    exact (Ring.jacobson_lt_top R).ne ((Ideal.eq_top_iff_one (Ring.jacobson R)).mpr h1)
/-- Every $t$-fine ring is a fine ring. -/
instance IsTFineRing.toIsFineRing [IsTFineRing R] : IsFineRing R := by
  obtain ⟨hnt, h⟩ := (isTFineRing_iff (R := R)).mp inferInstance
  exact isFineRing_iff.mpr ⟨hnt, fun x hx ↦ (h x hx).isFineElement⟩
/-- Every fine ring is a generalized fine ring ($\mathrm{J}(R) = 0$ by simplicity). -/
instance IsFineRing.toIsGeneralizedFineRing [IsFineRing R] : IsGeneralizedFineRing R := by
  obtain ⟨hnt, h⟩ := (isFineRing_iff (R := R)).mp inferInstance
  have hJ : Ring.jacobson R = ⊥ := jacobson_eq_bot_of_isSimpleRing
  exact isGeneralizedFineRing_iff.mpr ⟨hnt, fun x hx ↦ h x (by rwa [hJ, Ideal.mem_bot] at hx)⟩
/-- Every $t$-fine ring is a generalized $t$-fine ring ($\mathrm{J}(R) = 0$ by simplicity). -/
instance IsTFineRing.toIsGeneralizedTFineRing [IsTFineRing R] : IsGeneralizedTFineRing R := by
  obtain ⟨hnt, h⟩ := (isTFineRing_iff (R := R)).mp inferInstance
  have hJ : Ring.jacobson R = ⊥ := jacobson_eq_bot_of_isSimpleRing
  exact isGeneralizedTFineRing_iff.mpr ⟨hnt, fun x hx ↦ h x (by rwa [hJ, Ideal.mem_bot] at hx)⟩
/-- Every generalized $t$-fine ring is a generalized fine ring. -/
instance IsGeneralizedTFineRing.toIsGeneralizedFineRing [IsGeneralizedTFineRing R] :
    IsGeneralizedFineRing R := by
  obtain ⟨hnt, h⟩ := (isGeneralizedTFineRing_iff (R := R)).mp inferInstance
  exact isGeneralizedFineRing_iff.mpr ⟨hnt, fun x hx ↦ (h x hx).isFineElement⟩
/-- Every division ring is a fine ring ($x = x + 0$ for $x \neq 0$). -/
theorem DivisionRing.isFineRing (D : Type*) [DivisionRing D] : IsFineRing D :=
  isFineRing_iff.mpr ⟨inferInstance, fun x hx ↦ ⟨Units.mk0 x hx, 0, IsNilpotent.zero, add_zero x⟩⟩
/-- In any von Neumann regular ring $R$, the Jacobson radical $\mathrm{J}(R)$ is zero. -/
theorem jacobson_eq_bot_of_isVonNeumannRegular [Ring.IsVonNeumannRegular R] :
    Ring.jacobson R = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr ?_
  obtain ⟨y, hy⟩ := Ring.IsVonNeumannRegular.exists_mul_self x
  let e : R := y * x
  obtain ⟨u, hu_eq⟩ : IsUnit (1 - e) := by
    simpa [sub_eq_add_neg] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
      ((Ring.jacobson R).mul_mem_left y hx) (-1)
  have hmul : (1 - e) * e = 0 := by
    calc (1 - e) * e = y * x - y * (x * y * x) := by simp [e, sub_mul, mul_assoc]
      _ = 0 := by rw [hy, sub_self]
  have he0 : e = 0 := by
    rw [← one_mul e, ← Units.inv_mul u, mul_assoc, hu_eq, hmul, mul_zero]
  simpa [e, mul_assoc, he0] using hy.symm

private lemma finite_range_eval₂RingHom_of_monic {A : Type*} [CommRing A] [Finite A]
    (f : A →+* R) (x : R) (hcomm : ∀ a : A, Commute (f a) x) {P : Polynomial A} (hP : P.Monic)
    (hPx : Polynomial.eval₂ f x P = 0) :
    Finite (Polynomial.eval₂RingHom' f x hcomm).range := by
  let φ : Polynomial A →+* R := Polynomial.eval₂RingHom' f x hcomm
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton R :=
      subsingleton_of_zero_eq_one (by simpa using congrArg f (Subsingleton.elim (0 : A) 1))
    exact Finite.of_subsingleton
  · let m : ℕ := P.natDegree
    let g : (Fin m → A) → φ.range := fun v ↦
      ⟨φ (∑ i : Fin m, Polynomial.monomial (i : ℕ) (v i)), ⟨_, rfl⟩⟩
    refine Finite.of_surjective g fun ⟨_, Q, rfl⟩ ↦ ?_
    let rem : Polynomial A := Q %ₘ P
    refine ⟨fun i ↦ rem.coeff (i : ℕ), Subtype.ext ?_⟩
    have hrem_eq : ∑ i : Fin m, Polynomial.monomial (i : ℕ) (rem.coeff (i : ℕ)) = rem := by
      ext k; rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hk : k < m
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · rintro ⟨j, _⟩ _ hne; simp [show j ≠ k from fun h ↦ hne (Fin.ext h)]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · symm; by_contra hcoeff
          have hdeg_lt : rem.degree < P.degree := Polynomial.degree_modByMonic_lt Q hP
          rw [Polynomial.degree_eq_natDegree hP.ne_zero] at hdeg_lt
          exact hk (WithBot.coe_lt_coe.mp
            (lt_of_le_of_lt (Polynomial.le_degree_of_ne_zero hcoeff) hdeg_lt))
        · rintro ⟨j, hj⟩ _; simp [show (j : ℕ) ≠ k by omega]
    change φ (∑ i : Fin m, Polynomial.monomial (i : ℕ) (rem.coeff (i : ℕ))) = φ Q
    have hφP : φ P = 0 := hPx
    rw [hrem_eq, ← Polynomial.modByMonic_add_div Q P, map_add, map_mul, hφP, zero_mul, add_zero]

/-- Every finite field is a locally finite field. -/
instance IsLocallyFiniteField.of_finite (F : Type*) [Field F] [Finite F] :
    IsLocallyFiniteField F := ⟨fun _ ↦ Subtype.finite⟩
/-- A field $F$ is locally finite if and only if its multiplicative group $F^\times$ is torsion. -/
theorem isLocallyFiniteField_iff_isMulTorsion_units {F : Type*} [Field F] :
    IsLocallyFiniteField F ↔ IsMulTorsion Fˣ := by
  classical
  refine ⟨fun h u ↦ ?_, fun hT ↦ ⟨fun S ↦ ?_⟩⟩
  · let S : Finset F := {(u : F), ((u⁻¹ : Fˣ) : F)}
    have : Finite (Subring.closure (S : Set F)) := h.finite_subringClosure S
    let A : Subring F := Subring.closure (S : Set F)
    let uA : Aˣ := ⟨⟨(u : F), Subring.subset_closure (by simp [S])⟩,
      ⟨((u⁻¹ : Fˣ) : F), Subring.subset_closure (by simp [S])⟩,
      Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
    have hmap : Units.map A.subtype.toMonoidHom uA = u := Units.ext rfl
    exact hmap ▸ (Units.map A.subtype.toMonoidHom).isOfFinOrder (isOfFinOrder_of_finite uA)
  · have hp0 : ringChar F ≠ 0 := fun h0 ↦ by
      have : CharZero F := @CharP.charP_to_charZero F _ (h0 ▸ ringChar.charP F)
      obtain ⟨m, hm_pos, hu2m⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp (hT (Units.mk0 (2 : F) two_ne_zero))
      have heq : 2 ^ m = 1 := Nat.cast_injective (R := F) (by simpa using congrArg Units.val hu2m)
      have hgt : 1 < 2 ^ m := one_lt_pow₀ (by decide : 1 < 2) hm_pos.ne'
      omega
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Subring.closure_empty]
      let p : ℕ := ringChar F; have : NeZero p := ⟨hp0⟩
      let c : ZMod p →+* F := ZMod.castHom dvd_rfl F
      exact Finite.of_injective (Subring.inclusion (bot_le : (⊥ : Subring F) ≤ c.range))
        (Subring.inclusion_injective _)
    | @insert a s _ ih =>
      rw [Finset.coe_insert]
      by_cases ha0 : a = 0
      · subst ha0
        have hcl : Subring.closure (insert (0 : F) (s : Set F)) = Subring.closure (s : Set F) :=
          le_antisymm
            (Subring.closure_le.mpr (Set.insert_subset (Subring.zero_mem _) Subring.subset_closure))
            (Subring.closure_mono (Set.subset_insert _ _))
        rwa [hcl]
      · let A : Subring F := Subring.closure (s : Set F)
        obtain ⟨m, hm_pos, huam⟩ := isOfFinOrder_iff_pow_eq_one.mp (hT (Units.mk0 a ha0))
        have ham : a ^ m = 1 := by simpa using congrArg Units.val huam
        have hcomm : ∀ x : A, Commute (A.subtype x) a := fun _ ↦ mul_comm _ a
        let P : Polynomial A := Polynomial.X ^ m - 1
        have hP_monic : P.Monic := by
          simpa [P] using Polynomial.monic_X_pow_sub_C (1 : A) hm_pos.ne'
        have : Finite (Polynomial.eval₂RingHom' A.subtype a hcomm).range :=
          finite_range_eval₂RingHom_of_monic A.subtype a hcomm hP_monic (by simp [P, ham])
        have hle : Subring.closure (insert a (s : Set F)) ≤
            (Polynomial.eval₂RingHom' A.subtype a hcomm).range :=
          Subring.closure_le.mpr (Set.insert_subset ⟨Polynomial.X, by simp⟩ fun y hy ↦
            ⟨Polynomial.C ⟨y, Subring.subset_closure hy⟩, by simp⟩)
        exact Finite.of_injective (Subring.inclusion hle) (Subring.inclusion_injective hle)
/-- A field $F$ is locally finite if and only if $F$ is a $t$-fine ring. -/
theorem isLocallyFiniteField_iff_isTFineRing {F : Type*} [Field F] :
    IsLocallyFiniteField F ↔ IsTFineRing F := by
  rw [isLocallyFiniteField_iff_isMulTorsion_units, isTFineRing_iff]
  refine ⟨fun hT ↦ ⟨inferInstance, fun x hx ↦ ?_⟩, fun ⟨_, hTF⟩ u ↦ ?_⟩
  · exact ⟨Units.mk0 x hx, hT (Units.mk0 x hx), 0, IsNilpotent.zero, add_zero x⟩
  · obtain ⟨v, hv, q, hq, hvq⟩ := hTF (u : F) u.ne_zero
    rw [hq.eq_zero, add_zero] at hvq; exact Units.ext hvq.symm ▸ hv

end HierarchyAndLocallyFiniteFields

/-! ### Preliminary results on generalized $t$-fine rings -/

section PreliminaryResults

variable {R : Type*} [Ring R]

/-- A ring $R$ is $t$-fine if and only if $R$ is generalized $t$-fine and $\mathrm{J}(R) = 0$. -/
theorem isTFineRing_iff_isGeneralizedTFineRing_and_jacobson_eq_bot :
    IsTFineRing R ↔ IsGeneralizedTFineRing R ∧ Ring.jacobson R = ⊥ := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hJ⟩ ↦ ⟨?_⟩⟩
  · have : IsTFineRing R := h; exact ⟨inferInstance, jacobson_eq_bot_of_isSimpleRing⟩
  · exact (show {x : R | x ≠ 0} = {x : R | x ∉ Ring.jacobson R} by ext x; simp [hJ]).trans
      hG.setOf_notMem_jacobson_eq
/-- Every generalized $t$-fine von Neumann regular ring is $t$-fine. -/
theorem isTFineRing_of_isGeneralizedTFineRing_of_isVonNeumannRegular
    [Ring.IsVonNeumannRegular R] [IsGeneralizedTFineRing R] : IsTFineRing R :=
  isTFineRing_iff_isGeneralizedTFineRing_and_jacobson_eq_bot.mpr
    ⟨inferInstance, jacobson_eq_bot_of_isVonNeumannRegular⟩
/-- Over any generalized $t$-fine ring $R$, every element of $R$ belongs either to
$1 + \mathrm{J}(R)$ or to $\mathcal{T}(R) + \mathfrak{u}(R)$. -/
theorem univ_eq_one_add_jacobson_union_of_isGeneralizedTFineRing [IsGeneralizedTFineRing R] :
    (Set.univ : Set R) = {r : R | ∃ j ∈ Ring.jacobson R, 1 + j = r} ∪
      {r : R | ∃ u ∈ torsionUnitSet R, ∃ v ∈ unipotentSet R, u + v = r} := by
  ext r; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
  by_cases h1r : 1 - r ∈ Ring.jacobson R
  · exact Or.inl ⟨-(1 - r), (Ring.jacobson R).neg_mem h1r, by abel⟩
  · obtain ⟨u, hu, a, ha, hua⟩ :=
      ((isGeneralizedTFineRing_iff (R := R)).mp inferInstance).2 (1 - r) h1r
    refine Or.inr ⟨-(u : R), neg_mem_torsionUnitSet_iff.mpr ⟨u, hu, rfl⟩,
      1 + (-a), ⟨-a, ha.neg, rfl⟩, ?_⟩
    rw [show -(u : R) + (1 + -a) = 1 - ((u : R) + a) by abel, hua, sub_sub_cancel]
/-- Over a nontrivial ring $R$, $R$ is generalized $t$-fine if and only if
$R = (1 + \mathrm{J}(R)) \cup (\mathcal{T}(R) + \mathfrak{u}(R))$. -/
theorem isGeneralizedTFineRing_iff_univ_eq_one_add_jacobson_union [Nontrivial R] :
    IsGeneralizedTFineRing R ↔
      (Set.univ : Set R) = {r : R | ∃ j ∈ Ring.jacobson R, 1 + j = r} ∪
        {r : R | ∃ u ∈ torsionUnitSet R, ∃ v ∈ unipotentSet R, u + v = r} := by
  refine ⟨fun _ ↦ univ_eq_one_add_jacobson_union_of_isGeneralizedTFineRing, fun huniv ↦ ?_⟩
  refine isGeneralizedTFineRing_iff.mpr ⟨inferInstance, fun x hx ↦ ?_⟩
  have hmem : 1 + x ∈ (Set.univ : Set R) := Set.mem_univ (1 + x)
  rw [huniv] at hmem
  rcases hmem with ⟨j, hj, hjx⟩ | ⟨_, ⟨v, hv, rfl⟩, _, ⟨q, hq, rfl⟩, hvq⟩
  · exact False.elim (hx (add_left_cancel hjx ▸ hj))
  · exact ⟨v, hv, q, hq, add_left_cancel (a := (1 : R))
      (by rw [show 1 + ((v : R) + q) = (v : R) + (1 + q) by abel, hvq])⟩
/-- Over a nontrivial ring $R$, $R$ is $t$-fine if and only if
$R = \{1\} \cup (\mathcal{T}(R) + \mathfrak{u}(R))$. -/
theorem isTFineRing_iff_univ_eq_singleton_one_union [Nontrivial R] :
    IsTFineRing R ↔
      (Set.univ : Set R) = ({1} : Set R) ∪
        {r : R | ∃ u ∈ torsionUnitSet R, ∃ v ∈ unipotentSet R, u + v = r} := by
  refine ⟨fun h ↦ ?_, fun huniv ↦ ?_⟩
  · obtain ⟨hG, hJ⟩ := isTFineRing_iff_isGeneralizedTFineRing_and_jacobson_eq_bot.mp h
    have huniv := @univ_eq_one_add_jacobson_union_of_isGeneralizedTFineRing R _ hG
    rwa [show {r : R | ∃ j ∈ Ring.jacobson R, 1 + j = r} = ({1} : Set R) by
      ext r; simp [hJ, eq_comm]] at huniv
  · refine isTFineRing_iff.mpr ⟨inferInstance, fun x hx ↦ ?_⟩
    have hmem : 1 + x ∈ (Set.univ : Set R) := Set.mem_univ (1 + x)
    rw [huniv] at hmem
    rcases hmem with h1 | ⟨_, ⟨v, hv, rfl⟩, _, ⟨q, hq, rfl⟩, hvq⟩
    · rw [Set.mem_singleton_iff] at h1
      exact False.elim (hx (add_left_cancel (h1.trans (add_zero 1).symm)))
    · exact ⟨v, hv, q, hq, add_left_cancel (a := (1 : R))
        (by rw [show 1 + ((v : R) + q) = (v : R) + (1 + q) by abel, hvq])⟩

/-- Every generalized $t$-fine ring has positive characteristic ($\mathrm{char}(R) > 0$). -/
theorem ringChar_pos_of_isGeneralizedTFineRing [IsGeneralizedTFineRing R] : 0 < ringChar R := by
  have : Nontrivial R := IsGeneralizedTFineRing.nontrivial R
  obtain ⟨k, hk3, hkJ⟩ : ∃ k : ℕ, 3 ≤ k ∧ (k : R) ∉ Ring.jacobson R := by
    by_cases h3 : ((3 : ℕ) : R) ∉ Ring.jacobson R
    · exact ⟨3, le_rfl, h3⟩
    · push Not at h3; refine ⟨4, by decide, fun h4 ↦ ?_⟩
      have h1J : (1 : R) ∈ Ring.jacobson R :=
        (by norm_num : (1 : R) = ((4 : ℕ) : R) - ((3 : ℕ) : R)) ▸ (Ring.jacobson R).sub_mem h4 h3
      exact (Ring.jacobson_lt_top R).ne ((Ideal.eq_top_iff_one (Ring.jacobson R)).mpr h1J)
  obtain ⟨u, hu, q, hq, huq⟩ :=
    ((isGeneralizedTFineRing_iff (R := R)).mp inferInstance).2 (k : R) hkJ
  obtain ⟨m, hm_pos, hum⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hum_val : (u : R) ^ m = 1 := by simpa using congrArg Units.val hum
  have hq_eq : q = (k : R) - (u : R) := eq_sub_of_add_eq' huq
  have hku : Commute (k : R) (u : R) := k.cast_commute (u : R)
  have hkq : Commute (k : R) q := hq_eq ▸ Commute.sub_right rfl hku
  have huq_comm : Commute (u : R) q := hq_eq ▸ Commute.sub_right hku.symm rfl
  let s : R := ∑ i ∈ Finset.range m, (k : R) ^ i * (u : R) ^ (m - 1 - i)
  have hsq_comm : Commute s q :=
    Commute.sum_left _ _ _ fun i _ ↦ (hkq.pow_left i).mul_left (huq_comm.pow_left (m - 1 - i))
  have h3km : 3 ≤ k ^ m :=
    (pow_one 3).symm.le.trans ((Nat.pow_le_pow_right (by decide) hm_pos).trans
      (Nat.pow_le_pow_left hk3 m))
  have hcast : ((k ^ m - 1 : ℕ) : R) = s * q := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one, ← hum_val, ← hku.geom_sum₂_mul m,
      ← hq_eq]
  obtain ⟨n, hqn⟩ := hsq_comm.isNilpotent_mul_left hq
  have hdvd : ringChar R ∣ (k ^ m - 1) ^ n :=
    (ringChar.spec R _).mp (by rw [Nat.cast_pow, hcast, hqn])
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (pow_pos (by omega) n).ne' hdvd)

/-- **Danchev–Lam unipotent torsion theorem**: in any associative unital ring $R$ of positive
characteristic, every unipotent element $1 + q$ ($q \in \mathrm{Nil}(R)$) is a torsion unit. -/
theorem isOfFinOrder_unit_one_add_of_ringChar_pos (hchar : 0 < ringChar R) {q : R}
    (hq : IsNilpotent q) : ∃ u : Rˣ, IsOfFinOrder u ∧ (u : R) = 1 + q := by
  let N : ℕ := ringChar R; have : NeZero N := ⟨hchar.ne'⟩; obtain ⟨r, hqr⟩ := hq
  let c : ZMod N →+* R := ZMod.castHom dvd_rfl R
  have hcomm : ∀ z : ZMod N, Commute (c z) q := fun z ↦ by
    rw [← ZMod.natCast_zmod_val z, map_natCast]; exact z.val.cast_commute q
  let φ : Polynomial (ZMod N) →+* R := Polynomial.eval₂RingHom' c q hcomm
  have : Finite φ.range := finite_range_eval₂RingHom_of_monic c q hcomm
    (Polynomial.monic_X_pow r) (by simp [hqr])
  let qS : φ.range := ⟨q, ⟨Polynomial.X, by simp [φ]⟩⟩
  have hqS : IsNilpotent qS := ⟨r, Subtype.ext (by simpa [qS] using hqr)⟩
  obtain ⟨uS, huS_eq⟩ := hqS.isUnit_one_add
  refine ⟨Units.map φ.range.subtype.toMonoidHom uS,
    (Units.map φ.range.subtype.toMonoidHom).isOfFinOrder (isOfFinOrder_of_finite uS), ?_⟩
  change ((uS : φ.range) : R) = 1 + q; rw [huS_eq]; rfl
/-- Over any ring $R$ of positive characteristic, $\mathfrak{u}(R) \subseteq \mathcal{T}(R)$. -/
theorem unipotentSet_subset_torsionUnitSet_of_ringChar_pos (hchar : 0 < ringChar R) :
    unipotentSet R ⊆ torsionUnitSet R := by
  rintro _ ⟨q, hq, rfl⟩; exact isOfFinOrder_unit_one_add_of_ringChar_pos hchar hq
/-- Over any generalized $t$-fine ring $R$, $\mathfrak{u}(R) \subseteq \mathcal{T}(R)$. -/
theorem unipotentSet_subset_torsionUnitSet_of_isGeneralizedTFineRing [IsGeneralizedTFineRing R] :
    unipotentSet R ⊆ torsionUnitSet R :=
  unipotentSet_subset_torsionUnitSet_of_ringChar_pos ringChar_pos_of_isGeneralizedTFineRing

/-- If $R$ is a generalized $t$-fine ring, then its center $C(R)$ is a local ring and the unit
group $\mathcal{U}(C(R))$ is a torsion group. -/
theorem isLocalRing_center_and_isMulTorsion_units_of_isGeneralizedTFineRing
    [IsGeneralizedTFineRing R] :
    IsLocalRing (Subring.center R) ∧ IsMulTorsion (Subring.center R)ˣ := by
  have : Nontrivial R := IsGeneralizedTFineRing.nontrivial R
  have hntC : Nontrivial (Subring.center R) := ⟨⟨1, 0, Subtype.coe_ne_coe.mp one_ne_zero⟩⟩
  have hcenter : ∀ r : Subring.center R, (r : R) ∉ Ring.jacobson R →
      ∃ w : (Subring.center R)ˣ, IsOfFinOrder w ∧ (w : Subring.center R) = r := fun r hrJ ↦ by
    obtain ⟨u, hu, q, hq, huq⟩ :=
      ((isGeneralizedTFineRing_iff (R := R)).mp inferInstance).2 (r : R) hrJ
    have hru_inv : Commute (r : R) ((u⁻¹ : Rˣ) : R) :=
      (Subring.mem_center_iff.mp r.2 ((u⁻¹ : Rˣ) : R)).symm
    have hqu_inv : Commute ((u⁻¹ : Rˣ) : R) q :=
      eq_sub_of_add_eq' huq ▸ (hru_inv.sub_left (Commute.refl (u : R)).units_inv_right).symm
    obtain ⟨v, hv, hv_eq⟩ := unipotentSet_subset_torsionUnitSet_of_isGeneralizedTFineRing
      ⟨_, hqu_inv.isNilpotent_mul_left hq, rfl⟩
    have huv_val : ((u * v : Rˣ) : R) = (r : R) := by
      rw [Units.val_mul, hv_eq, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, huq]
    have huv_comm_u : (u * v) * u = u * (u * v) := Units.ext <| by
      simp only [Units.val_mul, huv_val]; exact (Subring.mem_center_iff.mp r.2 (u : R)).symm
    have huv_comm : Commute u v :=
      (mul_left_cancel (a := u) (by simpa [mul_assoc] using huv_comm_u)).symm
    obtain ⟨w, hw_eq⟩ : IsUnit r := (isUnit_map_iff (Subring.center R).subtype r).mp
      (by change IsUnit (r : R); rw [← huv_val]; exact (u * v).isUnit)
    obtain ⟨m, hm_pos, huvm⟩ := isOfFinOrder_iff_pow_eq_one.mp (huv_comm.isOfFinOrder_mul hu hv)
    refine ⟨w, isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, Units.ext (Subtype.ext ?_)⟩, hw_eq⟩
    calc (((w ^ m : (Subring.center R)ˣ) : Subring.center R) : R)
        = (((w : Subring.center R) : R)) ^ m := by simp
      _ = (((u * v) ^ m : Rˣ) : R) := by rw [hw_eq, ← huv_val, Units.val_pow_eq_pow_val]
      _ = 1 := by rw [huvm]; rfl
  refine ⟨@IsLocalRing.of_nonunits_add (Subring.center R) _ hntC fun a b ha hb huv ↦ ?_, fun w ↦ ?_⟩
  · have haJ : (a : R) ∈ Ring.jacobson R := by
      by_contra haJ; obtain ⟨w, _, hw⟩ := hcenter a haJ; exact ha (hw ▸ w.isUnit)
    have hbJ : (b : R) ∈ Ring.jacobson R := by
      by_contra hbJ; obtain ⟨w, _, hw⟩ := hcenter b hbJ; exact hb (hw ▸ w.isUnit)
    obtain ⟨u, hu⟩ := huv.map (Subring.center R).subtype
    exact notMem_jacobson_of_isFineElement ⟨u, 0, IsNilpotent.zero, by rw [add_zero, hu]; rfl⟩
      ((Ring.jacobson R).add_mem haJ hbJ)
  · obtain ⟨u, hu⟩ := w.isUnit.map (Subring.center R).subtype
    have hwJ : ((w : Subring.center R) : R) ∉ Ring.jacobson R :=
      notMem_jacobson_of_isFineElement ⟨u, 0, IsNilpotent.zero, by rw [add_zero, hu]; rfl⟩
    obtain ⟨w', hw'_fin, hw'_eq⟩ := hcenter (w : Subring.center R) hwJ
    exact Units.ext hw'_eq.symm ▸ hw'_fin

private lemma exists_eq_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → ∃ r s : ℕ, 0 < s ∧ s.Coprime p ∧ m = p ^ r * s := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; by_cases hdvd : p ∣ m
    · obtain ⟨m', rfl⟩ := hdvd; have hm'_pos : 0 < m' := Nat.pos_of_mul_pos_left hm
      obtain ⟨r, s, hs_pos, hcop, rfl⟩ := ih m' (lt_mul_of_one_lt_left hm'_pos hp.one_lt) hm'_pos
      exact ⟨r + 1, s, hs_pos, hcop, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, m, hm, (hp.coprime_iff_not_dvd.mpr hdvd).symm, by simp⟩
private lemma isUnit_natCast_of_coprime {Q : Type*} [Ring Q] {s p : ℕ} (hcop : s.Coprime p)
    (hpQ : (p : Q) = 0) : IsUnit (s : Q) := by
  have hbez : (s : ℤ) * Nat.gcdA s p + (p : ℤ) * Nat.gcdB s p = 1 := by
    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab s p).symm
  have hcast := congrArg (Int.castRingHom Q) hbez
  simp only [map_add, map_mul, map_one, map_natCast, hpQ, zero_mul, add_zero] at hcast
  exact ⟨⟨(s : Q), (Nat.gcdA s p : Q), hcast, (s.cast_commute _).symm.eq.trans hcast⟩, rfl⟩

/-- Let $R$ be an associative local ring of positive characteristic. If $x \in \mathrm{J}(R)$ and
$1 + x \in \mathcal{T}(R)$, then $x \in \mathrm{Nil}(R)$. -/
theorem isNilpotent_of_mem_jacobson_of_one_add_mem_torsionUnitSet [IsLocalRing R]
    (hchar : 0 < ringChar R) {x : R} (hx : x ∈ Ring.jacobson R) (h1x : 1 + x ∈ torsionUnitSet R) :
    IsNilpotent x := by
  have : CharP (Subring.center R) (ringChar R) :=
    (Subring.center R).subtype.charP Subtype.val_injective (ringChar R)
  rcases (charP_zero_or_prime_power (Subring.center R) (ringChar R)).resolve_left hchar.ne' with
    ⟨p, k, hp_prime, _, hchar_eq⟩
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have hpJ : (p : R) ∈ Ring.jacobson R :=
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hpu ↦ by
      have hpk0 : (p : R) ^ k = 0 := by rw [← Nat.cast_pow, hchar_eq, ringChar.Nat.cast_ringChar]
      exact not_isUnit_zero (hpk0 ▸ hpu.pow k)
  obtain ⟨u, hu, hu_eq⟩ := h1x; obtain ⟨m, hm_pos, hum⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have h1xm : (1 + x) ^ m = 1 := by rw [← hu_eq, ← Units.val_pow_eq_pow_val, hum, Units.val_one]
  obtain ⟨r, s, _, hcop, rfl⟩ := exists_eq_prime_pow_mul_coprime hp m hm_pos
  let y : R := (1 + x) ^ s - 1
  have h1y_pow : (1 + y) ^ p ^ r = 1 := by
    rw [show 1 + y = (1 + x) ^ s from add_sub_cancel 1 _, ← pow_mul, mul_comm s (p ^ r), h1xm]
  let Ip : Ideal R := Ideal.span {(p : R)}
  have : Ip.IsTwoSided := ⟨fun {z} b hz ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact Submodule.mem_span_singleton.mpr ⟨a * b, by
      change (a * b) * (p : R) = (a * (p : R)) * b
      rw [mul_assoc, (p.cast_commute b).symm.eq, ← mul_assoc]⟩⟩
  have : Nontrivial (R ⧸ Ip) :=
    Ring.nontrivial_quotient_of_le_jacobson (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ))
  let πp : R →+* R ⧸ Ip := Ideal.Quotient.mk Ip
  have hpQ : (p : R ⧸ Ip) = 0 := by
    rw [← map_natCast πp, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have : CharP (R ⧸ Ip) p := ⟨fun n ↦ ⟨fun hn ↦ by
      by_contra hndvd
      exact not_isUnit_zero
        (hn ▸ isUnit_natCast_of_coprime (hp.coprime_iff_not_dvd.mpr hndvd).symm hpQ),
    fun ⟨d, hd⟩ ↦ by rw [hd, Nat.cast_mul, hpQ, zero_mul]⟩⟩
  have : ExpChar (R ⧸ Ip) p := ExpChar.prime hp
  have hπy_pow : πp (y ^ p ^ r) = 0 := by
    have h := congrArg πp h1y_pow
    rw [map_pow, map_add, map_one, add_comm (1 : R ⧸ Ip) (πp y),
      ExpChar.add_one_pow_expChar_pow p (πp y) r, ← map_pow, add_comm] at h
    exact add_left_cancel (h.trans (add_zero 1).symm)
  obtain ⟨a, ha_eq⟩ := Submodule.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hπy_pow)
  change a * (p : R) = y ^ p ^ r at ha_eq
  have hy_nil : IsNilpotent y := ⟨p ^ r * k, by
    rw [pow_mul, ← ha_eq, (p.cast_commute a).symm.mul_pow, ← Nat.cast_pow, hchar_eq,
      ringChar.Nat.cast_ringChar, mul_zero]⟩
  let qx : R := ∑ i ∈ Finset.range s, (1 + x) ^ i
  have hqxx : qx * x = y :=
    eq_sub_of_add_eq (by simpa [qx, add_comm 1 x] using geom_sum_mul_add x s)
  have hcomm_x_qx : Commute x qx :=
    Commute.sum_right _ _ _ fun i _ ↦ ((Commute.one_right x).add_right rfl).pow_right i
  obtain ⟨uq, huq_eq⟩ : IsUnit qx := by
    rw [← Ring.isUnit_quotient_jacobson_iff]
    let πJ : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
    have hπJx : πJ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [show πJ qx = (s : R ⧸ Ring.jacobson R) by simp [qx, map_sum, hπJx]]
    exact isUnit_natCast_of_coprime hcop
      ((map_natCast πJ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hpJ))
  have hcomm_uinv_y : Commute ((uq⁻¹ : Rˣ) : R) y := by
    rw [← hqxx, ← huq_eq]
    exact ((Commute.refl (uq : R)).units_inv_left).mul_right
      ((huq_eq ▸ hcomm_x_qx.symm).units_inv_left)
  have hx_eq : x = ((uq⁻¹ : Rˣ) : R) * y := by
    rw [← hqxx, ← huq_eq, ← mul_assoc, Units.inv_mul, one_mul]
  exact hx_eq ▸ hcomm_uinv_y.isNilpotent_mul_left hy_nil
/-- In any NR generalized fine ring $R$, $\mathrm{Nil}(R) \subseteq \mathrm{J}(R)$. -/
theorem nilpotentSet_subset_jacobson_of_isNRRing_of_isGeneralizedFineRing [IsNRRing R]
    [IsGeneralizedFineRing R] : nilpotentSet R ⊆ (Ring.jacobson R : Set R) := by
  intro a ha; by_contra haJ
  obtain ⟨u, b, hb, hub⟩ := ((isGeneralizedFineRing_iff (R := R)).mp inferInstance).2 a haJ
  have hu_eq : (u : R) = a + (-b) := by rw [← hub]; abel
  obtain ⟨n, hun⟩ := (hu_eq ▸ IsNRRing.add_isNilpotent ha hb.neg : IsNilpotent (u : R))
  exact not_isUnit_zero (hun ▸ u.isUnit.pow n)
private lemma isLocalRing_of_isNRRing_of_isGeneralizedFineRing [IsNRRing R]
    [IsGeneralizedFineRing R] : IsLocalRing R := by
  have hunit : ∀ a : R, a ∉ Ring.jacobson R → IsUnit a := fun a haJ ↦ by
    obtain ⟨u, n, hn, rfl⟩ := ((isGeneralizedFineRing_iff (R := R)).mp inferInstance).2 a haJ
    have hnJ : n ∈ Ring.jacobson R :=
      nilpotentSet_subset_jacobson_of_isNRRing_of_isGeneralizedFineRing hn
    rw [← Ring.isUnit_quotient_jacobson_iff, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hnJ,
      add_zero]
    exact u.isUnit.map _
  refine IsLocalRing.of_nonunits_add fun a b ha hb hab ↦ ?_
  obtain ⟨u, hu⟩ := hab
  exact notMem_jacobson_of_isFineElement ⟨u, 0, IsNilpotent.zero, by rw [add_zero, hu]⟩
    ((Ring.jacobson R).add_mem (by_contra fun h ↦ ha (hunit a h))
      (by_contra fun h ↦ hb (hunit b h)))
/-- In any NR generalized $t$-fine ring $R$, every element of $\mathrm{J}(R)$ is nilpotent. -/
theorem isNilpotent_mem_jacobson_of_isNRRing_of_isGeneralizedTFineRing [IsNRRing R]
    [IsGeneralizedTFineRing R] {x : R} (hx : x ∈ Ring.jacobson R) : IsNilpotent x := by
  have : IsLocalRing R := isLocalRing_of_isNRRing_of_isGeneralizedFineRing
  obtain ⟨u1x, hu1x⟩ : IsUnit (1 + x) := by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx 1
  obtain ⟨v, hv, q, hq, hvq⟩ := ((isGeneralizedTFineRing_iff (R := R)).mp inferInstance).2 (1 + x)
    (notMem_jacobson_of_isFineElement ⟨u1x, 0, IsNilpotent.zero, by rw [add_zero, hu1x]⟩)
  have hqJ : q ∈ Ring.jacobson R :=
    nilpotentSet_subset_jacobson_of_isNRRing_of_isGeneralizedFineRing hq
  have h1z : 1 + (x - q) ∈ torsionUnitSet R := ⟨v, hv, by
    rw [← add_sub_cancel_right (v : R) q, hvq]; abel⟩
  have hz_nil : IsNilpotent (x - q) := isNilpotent_of_mem_jacobson_of_one_add_mem_torsionUnitSet
    ringChar_pos_of_isGeneralizedTFineRing ((Ring.jacobson R).sub_mem hx hqJ) h1z
  exact (sub_add_cancel x q).symm ▸ IsNRRing.add_isNilpotent hz_nil hq
/-- Let $R$ be an NR ring. Then $R$ is a generalized $t$-fine ring if and only if $R$ is a local
ring and its group of units $R^\times$ is torsion. -/
theorem isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing [IsNRRing R] :
    IsGeneralizedTFineRing R ↔ IsLocalRing R ∧ IsMulTorsion Rˣ := by
  refine ⟨fun h ↦ ?_, fun ⟨hloc, htor⟩ ↦ ?_⟩
  · have : IsGeneralizedTFineRing R := h
    refine ⟨isLocalRing_of_isNRRing_of_isGeneralizedFineRing, fun c ↦ ?_⟩
    obtain ⟨w, hw, s, hs, hws⟩ := ((isGeneralizedTFineRing_iff (R := R)).mp inferInstance).2 (c : R)
      (notMem_jacobson_of_isFineElement ⟨c, 0, IsNilpotent.zero, add_zero (c : R)⟩)
    obtain ⟨k, hk_pos, hwk⟩ := isOfFinOrder_iff_pow_eq_one.mp hw
    have hwk_val : (w : R) ^ k = 1 := by simpa using congrArg Units.val hwk
    have hsJ : s ∈ Ring.jacobson R :=
      nilpotentSet_subset_jacobson_of_isNRRing_of_isGeneralizedFineRing hs
    have hs'J : (c : R) ^ k - 1 ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      let πJ : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
      change πJ ((c : R) ^ k - 1) = 0
      rw [map_sub, map_one, map_pow, ← hws, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hsJ,
        add_zero, ← map_pow, hwk_val, map_one, sub_self]
    obtain ⟨u', hu'_fin, hu'_eq⟩ := unipotentSet_subset_torsionUnitSet_of_isGeneralizedTFineRing
      ⟨_, isNilpotent_mem_jacobson_of_isNRRing_of_isGeneralizedTFineRing hs'J,
        add_sub_cancel 1 ((c : R) ^ k)⟩
    have hck_eq : c ^ k = u' := Units.ext (by simpa using hu'_eq.symm)
    obtain ⟨t, ht_pos, hckt⟩ := isOfFinOrder_iff_pow_eq_one.mp (hck_eq ▸ hu'_fin)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k * t, mul_pos hk_pos ht_pos, by rwa [pow_mul]⟩
  · have : IsLocalRing R := hloc
    refine isGeneralizedTFineRing_iff.mpr ⟨inferInstance, fun x hx ↦ ?_⟩
    obtain ⟨u, rfl⟩ : IsUnit x :=
      by_contra fun hnu ↦ hx (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu)
    exact ⟨u, htor u, 0, IsNilpotent.zero, add_zero (u : R)⟩

end PreliminaryResults

/-! ### Separating witnesses for the four-class inclusion diagram -/

section SeparatingWitnesses

/-- The finite field $\mathbb{F}_2$ (`ZMod 2`) is a $t$-fine ring, witnessing non-emptiness of the
bottom class in the four-class inclusion diagram. -/
theorem isTFineRing_zmod_two : IsTFineRing (ZMod 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isLocallyFiniteField_iff_isTFineRing.mp inferInstance
/-- The rational field $\mathbb{Q}$ is a fine ring (hence generalized fine) that is not
generalized $t$-fine (hence not $t$-fine). -/
theorem isFineRing_rat_and_not_isGeneralizedTFineRing :
    IsFineRing ℚ ∧ ¬ IsGeneralizedTFineRing ℚ := by
  refine ⟨DivisionRing.isFineRing ℚ, fun h ↦ ?_⟩
  have : IsGeneralizedTFineRing ℚ := h
  exact lt_irrefl 0 (ringChar.eq_zero (R := ℚ) ▸ ringChar_pos_of_isGeneralizedTFineRing)
/-- The ring $\mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) is a generalized $t$-fine ring that is neither
fine nor $t$-fine. -/
theorem isGeneralizedTFineRing_zmod_four_and_not_isFineRing :
    IsGeneralizedTFineRing (ZMod 4) ∧ ¬ IsFineRing (ZMod 4) ∧ ¬ IsTFineRing (ZMod 4) := by
  have hloc : IsLocalRing (ZMod 4) := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change IsLocalRing (ZMod (2 ^ 2)); exact inferInstance
  have hGTF : IsGeneralizedTFineRing (ZMod 4) :=
    isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing.mpr
      ⟨hloc, fun u ↦ isOfFinOrder_of_finite u⟩
  have hnotF : ¬ IsFineRing (ZMod 4) := fun hF ↦
    notMem_jacobson_of_isFineElement
      ((isFineRing_iff.mp hF).2 (2 : ZMod 4) (by decide)) Ring.two_mem_jacobson_zmod_four
  exact ⟨hGTF, hnotF, fun hTF ↦ hnotF hTF.toIsFineRing⟩

private lemma mem_jacobson_powerSeries_of_constantCoeff_eq_zero {F : Type*} [Field F]
    {f : PowerSeries F} (hf : PowerSeries.constantCoeff f = 0) :
    f ∈ Ring.jacobson (PowerSeries F) :=
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun g ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul, hf, mul_zero, add_zero]
    exact isUnit_one
/-- Over any field $F$, the formal power series ring $F\llbracket X\rrbracket$ (`PowerSeries F`)
is a generalized fine ring. -/
theorem isGeneralizedFineRing_powerSeries_of_field (F : Type*) [Field F] :
    IsGeneralizedFineRing (PowerSeries F) := by
  refine isGeneralizedFineRing_iff.mpr ⟨inferInstance, fun f hf ↦ ?_⟩
  have hc0 : PowerSeries.constantCoeff f ≠ 0 :=
    fun h0 ↦ hf (mem_jacobson_powerSeries_of_constantCoeff_eq_zero h0)
  obtain ⟨u, rfl⟩ :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 (PowerSeries.constantCoeff f) hc0)
  exact ⟨u, 0, IsNilpotent.zero, add_zero (u : PowerSeries F)⟩
/-- The formal power series ring $\mathbb{F}_2\llbracket X\rrbracket$ (`PowerSeries (ZMod 2)`) is
a generalized fine ring that is neither fine nor generalized $t$-fine. -/
theorem isGeneralizedFineRing_powerSeries_zmod_two_and_not_isFineRing_and_not_isGeneralizedTFineRing
    : IsGeneralizedFineRing (PowerSeries (ZMod 2)) ∧
      ¬ IsFineRing (PowerSeries (ZMod 2)) ∧ ¬ IsGeneralizedTFineRing (PowerSeries (ZMod 2)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨isGeneralizedFineRing_powerSeries_of_field (ZMod 2), fun hF ↦ ?_, fun hGTF ↦ ?_⟩
  · exact notMem_jacobson_of_isFineElement
      ((isFineRing_iff.mp hF).2 PowerSeries.X PowerSeries.X_ne_zero)
      (mem_jacobson_powerSeries_of_constantCoeff_eq_zero PowerSeries.constantCoeff_X)
  · have htor : IsMulTorsion (PowerSeries (ZMod 2))ˣ :=
      (isGeneralizedTFineRing_iff_isLocalRing_and_isMulTorsion_units_of_isNRRing.mp hGTF).2
    obtain ⟨u, hu_eq⟩ : IsUnit (1 + PowerSeries.X : PowerSeries (ZMod 2)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X,
        add_zero]
      exact isUnit_one
    obtain ⟨m, hm_pos, hum⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor u)
    have hcoe_eq :
        (((Polynomial.X + Polynomial.C (1 : ZMod 2)) ^ m : Polynomial (ZMod 2)) :
            PowerSeries (ZMod 2)) = ((1 : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
      rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_one,
        add_comm, Polynomial.coe_one, ← hu_eq, ← Units.val_pow_eq_pow_val, hum, Units.val_one]
    have hdeg := congrArg Polynomial.natDegree (Polynomial.coe_inj.mp hcoe_eq)
    have hmonic : (Polynomial.X + Polynomial.C (1 : ZMod 2)).Monic := Polynomial.monic_X_add_C 1
    rw [hmonic.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one, Polynomial.natDegree_one]
      at hdeg
    exact hm_pos.ne' hdeg

end SeparatingWitnesses

end Papers.arxiv_2609_19882
