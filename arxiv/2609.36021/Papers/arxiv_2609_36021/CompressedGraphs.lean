module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh S. Kadu, Vishnu Tanpure, "Zero
   divisors of Gorenstein Rings", arXiv:2609.36021, https://arxiv.org/abs/2609.36021v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ZeroDivisorCycles
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.RingTheory.Artinian.Module

/-!
# Compressed Zero-Divisor Graphs, Associate Class Graphs, and Core-Dominating Vertices

This module formalizes the algebraic and graph-theoretic foundations comparing the zero-divisor
graph $\Gamma(R)$, the associate class graph $\Gamma_A(R)$, and the compressed zero-divisor graph
$\Gamma_E(R)$ of a commutative ring $R$ under standard Lean axioms:

1. **Element annihilators and annihilator classes**: `elemAnnihilator R a`, `AnnihilatorEquiv R`,
   `annihilatorSetoid R`, and `annihilatorClass R a` ($[a]_E$), with zero/unit specializations,
   stability inside `Ring.nonZeroZeroDivisors R` and annihilator ideals, and product formulas.
2. **Associate classes and refinement**: `associateClass R a` ($[a]_A$) and the refinement
   $a \sim b \Rightarrow \mathrm{ann}(a) = \mathrm{ann}(b)$
   (`associateClass_subset_annihilatorClass`).
3. **Compressed and associate zero-divisor graphs**: quotient vertex types `CompressedVertex R` and
   `AssociateVertex R`, simple graphs `compressedZeroDivisorGraph R` and `associateClassGraph R`,
   functorial isomorphisms under `R ≃+* S`, the comparison map `associateToCompressed R` satisfying
   $\eta = \varphi \circ \psi$, and the graph-isomorphism predicate `IsGraphIso`.
4. **Connectedness and diameter bounds**: walk compression from $\Gamma(R)$ to $\Gamma_A(R)$ and
   $\Gamma_E(R)$ proving preconnectedness, connectedness, and diameter at most $3$.
5. **Graph boundary, core, and core-dominating vertices**: `graphBoundary G` ($B(G)$),
   `graphCore G` ($C(G)$), and `coreDominatingSet G` ($D(G)$), isomorphism invariance, equivalence
   of distance $3$ across $\Gamma(R)$, $\Gamma_A(R)$, and $\Gamma_E(R)$, core/boundary transfer,
   and the singleton-class criterion for $\eta : \Gamma(R) \to \Gamma_E(R)$ to be an isomorphism.

## Main declarations

* `Papers.arxiv_2609_36021.elemAnnihilator`, `Papers.arxiv_2609_36021.AnnihilatorEquiv`,
  `Papers.arxiv_2609_36021.annihilatorSetoid`, `Papers.arxiv_2609_36021.annihilatorClass`,
  `Papers.arxiv_2609_36021.associateClass`,
  `Papers.arxiv_2609_36021.annihilatorEquiv_of_associated`,
  `Papers.arxiv_2609_36021.associateClass_subset_annihilatorClass`.
* `Papers.arxiv_2609_36021.CompressedVertex`, `Papers.arxiv_2609_36021.toCompressedVertex`,
  `Papers.arxiv_2609_36021.compressedZeroDivisorGraph`,
  `Papers.arxiv_2609_36021.compressedZeroDivisorGraphIso`,
  `Papers.arxiv_2609_36021.AssociateVertex`, `Papers.arxiv_2609_36021.toAssociateVertex`,
  `Papers.arxiv_2609_36021.associateClassGraph`,
  `Papers.arxiv_2609_36021.associateClassGraphIso`,
  `Papers.arxiv_2609_36021.associateToCompressed`, `Papers.arxiv_2609_36021.IsGraphIso`.
* `Papers.arxiv_2609_36021.associateClassGraph_connected`,
  `Papers.arxiv_2609_36021.associateClassGraph_diam_le_three`,
  `Papers.arxiv_2609_36021.compressedZeroDivisorGraph_connected`,
  `Papers.arxiv_2609_36021.compressedZeroDivisorGraph_diam_le_three`.
* `Papers.arxiv_2609_36021.graphBoundary`, `Papers.arxiv_2609_36021.graphCore`,
  `Papers.arxiv_2609_36021.coreDominatingSet`,
  `Papers.arxiv_2609_36021.coreDominatingSetEquivOfIso`,
  `Papers.arxiv_2609_36021.edist_eq_three_tfae`, `Papers.arxiv_2609_36021.dist_eq_three_tfae`,
  `Papers.arxiv_2609_36021.mem_graphBoundary_tfae`,
  `Papers.arxiv_2609_36021.mem_graphCore_tfae`,
  `Papers.arxiv_2609_36021.graphCore_compressedZeroDivisorGraph_eq_image`,
  `Papers.arxiv_2609_36021.graphCore_associateClassGraph_eq_image`,
  `Papers.arxiv_2609_36021.isGraphIso_toCompressedVertex_iff_subsingleton`,
  `Papers.arxiv_2609_36021.isGraphIso_toCompressedVertex_iff_ncard_eq_one`.

## Source correspondence

* Section 1 ($\eta = \varphi \circ \psi$): `toAssociateVertex`, `toCompressedVertex`,
  `associateToCompressed`, `associateToCompressed_comp_toAssociateVertex`, `IsGraphIso`.
* Section 2.1–2.5: `elemAnnihilator`, `AnnihilatorEquiv`, `annihilatorClass`, `associateClass`,
  `annihilatorEquiv_of_associated`, `associateClass_subset_annihilatorClass`,
  `annihilatorClass_subset_elemAnnihilator`, `associateClass_subset_elemAnnihilator`,
  `compressedZeroDivisorGraph`, `associateClassGraph`.
* Section 2.10–2.12: `mem_elemAnnihilator_pi_iff`, `annihilatorEquiv_pi_iff`,
  `mem_associateClass_pi_iff`, `associateClassGraph_connected`, `associateClassGraph_diam_le_three`,
  `compressedZeroDivisorGraph_connected`, `compressedZeroDivisorGraph_diam_le_three`,
  `coreDominatingSet_eq_universalVerts_of_graphCore_eq_univ`.
* Definition 4.1: `graphBoundary`, `graphCore`,
  `disjoint_graphCore_graphBoundary`, `graphCore_union_graphBoundary`,
  `mem_graphCore_iff_edist_le_two`, `mem_graphCore_iff_dist_le_two`, `image_graphBoundary_of_iso`,
  `image_graphCore_of_iso`.
* Theorem 4.2: `edist_eq_three_tfae`, `dist_eq_three_tfae`,
  `associateClassGraph_edist_eq_three_iff`, `compressedZeroDivisorGraph_edist_eq_three_iff`,
  `associateClassGraph_dist_eq_three_iff`, `compressedZeroDivisorGraph_dist_eq_three_iff`.
* Corollary 4.3: `mem_graphBoundary_tfae`, `mem_graphCore_tfae`,
  `toAssociateVertex_mem_graphBoundary_iff`, `toCompressedVertex_mem_graphBoundary_iff`,
  `toAssociateVertex_mem_graphCore_iff`, `toCompressedVertex_mem_graphCore_iff`,
  `graphCore_compressedZeroDivisorGraph_eq_image`, `graphCore_associateClassGraph_eq_image`.
* Definition 5.1: `coreDominatingSet`, `image_coreDominatingSet_of_iso`,
  `coreDominatingSetEquivOfIso`, `enatCard_coreDominatingSet_eq_of_iso`,
  `cardinalMk_coreDominatingSet_eq_of_iso`, `ncard_coreDominatingSet_eq_of_iso`.
* Lemma 6.1: `isGraphIso_toCompressedVertex_iff_subsingleton`,
  `isGraphIso_toCompressedVertex_iff_ncard_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_36021

/-! ### 1. Element Annihilators and Annihilator Classes -/

section ElemAnnihilatorExplicit
variable (R : Type*) [CommSemiring R]

/-- The annihilator ideal $\mathrm{ann}_R(a) = \{x \in R \mid a x = 0\}$ of an element $a \in R$. -/
def elemAnnihilator (a : R) : Ideal R := (Ideal.span {a}).annihilator

theorem elemAnnihilator_def (a : R) : elemAnnihilator R a = (Ideal.span {a}).annihilator := rfl

/-- Equivalence of ring elements having identical annihilator ideals ($a \approx b$). -/
def AnnihilatorEquiv (a b : R) : Prop := elemAnnihilator R a = elemAnnihilator R b

theorem annihilatorEquiv_def (a b : R) :
    AnnihilatorEquiv R a b = (elemAnnihilator R a = elemAnnihilator R b) := rfl

/-- `AnnihilatorEquiv R` is reflexive. -/
@[refl] theorem annihilatorEquiv_refl (a : R) : AnnihilatorEquiv R a a := rfl

/-- The annihilator class $[a]_E = \{x \in R \mid \mathrm{ann}_R(x) = \mathrm{ann}_R(a)\}$. -/
def annihilatorClass (a : R) : Set R := {x : R | elemAnnihilator R x = elemAnnihilator R a}

theorem annihilatorClass_def (a : R) :
    annihilatorClass R a = {x : R | elemAnnihilator R x = elemAnnihilator R a} := rfl

/-- Every element belongs to its own annihilator class. -/
theorem self_mem_annihilatorClass (a : R) : a ∈ annihilatorClass R a := rfl

/-- Every annihilator class is nonempty. -/
theorem annihilatorClass_nonempty (a : R) : (annihilatorClass R a).Nonempty :=
  ⟨a, self_mem_annihilatorClass R a⟩

end ElemAnnihilatorExplicit

section ElemAnnihilatorImplicit
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp, grind =] theorem mem_elemAnnihilator_iff {a x : R} :
    x ∈ elemAnnihilator R a ↔ a * x = 0 := by
  rw [elemAnnihilator, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]

/-- Symmetry of membership in `elemAnnihilator`. -/
theorem mem_elemAnnihilator_comm {a x : R} :
    x ∈ elemAnnihilator R a ↔ a ∈ elemAnnihilator R x := by
  rw [mem_elemAnnihilator_iff, mem_elemAnnihilator_iff, mul_comm]

variable (R) in
/-- The annihilator ideal of `0` is `⊤`. -/
@[simp] theorem elemAnnihilator_zero : elemAnnihilator R 0 = ⊤ := by ext x; simp

/-- The annihilator ideal of `a` equals `⊤` if and only if `a = 0`. -/
@[simp] theorem elemAnnihilator_eq_top_iff {a : R} : elemAnnihilator R a = ⊤ ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ elemAnnihilator_zero R⟩
  simpa using mem_elemAnnihilator_iff.mp (h ▸ Submodule.mem_top : (1 : R) ∈ elemAnnihilator R a)

/-- Every unit has trivial annihilator ideal `⊥`. -/
theorem elemAnnihilator_of_isUnit {u : R} (hu : IsUnit u) : elemAnnihilator R u = ⊥ := by
  ext x; rw [mem_elemAnnihilator_iff, Ideal.mem_bot, hu.mul_right_eq_zero]

variable (R) in
/-- The annihilator ideal of `1` is `⊥`. -/
@[simp] theorem elemAnnihilator_one : elemAnnihilator R 1 = ⊥ :=
  elemAnnihilator_of_isUnit isUnit_one

/-- Multiplying on the left by a unit preserves the annihilator ideal. -/
theorem elemAnnihilator_mul_of_isUnit {u : R} (hu : IsUnit u) (a : R) :
    elemAnnihilator R (u * a) = elemAnnihilator R a := by
  ext x; rw [mem_elemAnnihilator_iff, mem_elemAnnihilator_iff, mul_assoc, hu.mul_right_eq_zero]

/-- Multiplying on the right by a unit preserves the annihilator ideal. -/
theorem elemAnnihilator_mul_of_isUnit_right (a : R) {u : R} (hu : IsUnit u) :
    elemAnnihilator R (a * u) = elemAnnihilator R a := by
  rw [mul_comm, elemAnnihilator_mul_of_isUnit hu a]

/-- An element `a : R` has nonzero annihilator ideal iff `a ∈ Ring.zeroDivisors R`. -/
theorem elemAnnihilator_ne_bot_iff {a : R} :
    elemAnnihilator R a ≠ ⊥ ↔ a ∈ Ring.zeroDivisors R := by
  rw [Submodule.ne_bot_iff, Ring.mem_zeroDivisors_iff]
  simp only [mem_elemAnnihilator_iff, and_comm]

/-- A ring equivalence preserves and reflects equality of element annihilators. -/
theorem elemAnnihilator_map_eq_iff (e : R ≃+* S) {a b : R} :
    elemAnnihilator S (e a) = elemAnnihilator S (e b) ↔
      elemAnnihilator R a = elemAnnihilator R b := by
  simp only [SetLike.ext_iff, mem_elemAnnihilator_iff]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (e x)
    rwa [← map_mul, ← map_mul, map_eq_zero_iff e e.injective,
      map_eq_zero_iff e e.injective] at hx
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, map_eq_zero_iff e e.injective, map_eq_zero_iff e e.injective, h x]

@[simp, grind =] theorem annihilatorEquiv_iff {a b : R} :
    AnnihilatorEquiv R a b ↔ elemAnnihilator R a = elemAnnihilator R b := Iff.rfl

/-- `AnnihilatorEquiv R` is symmetric. -/
@[symm] theorem AnnihilatorEquiv.symm {a b : R} (h : AnnihilatorEquiv R a b) :
    AnnihilatorEquiv R b a := Eq.symm h

/-- `AnnihilatorEquiv R` is transitive. -/
@[trans] theorem AnnihilatorEquiv.trans {a b c : R} (hab : AnnihilatorEquiv R a b)
    (hbc : AnnihilatorEquiv R b c) : AnnihilatorEquiv R a c := Eq.trans hab hbc

variable (R) in
/-- The setoid on `R` induced by equality of annihilator ideals (`AnnihilatorEquiv R`). -/
def annihilatorSetoid : Setoid R where
  r := AnnihilatorEquiv R
  iseqv := by exact ⟨annihilatorEquiv_refl R, AnnihilatorEquiv.symm, AnnihilatorEquiv.trans⟩

variable (R) in
theorem annihilatorSetoid_def (a b : R) :
    (annihilatorSetoid R).r a b = AnnihilatorEquiv R a b := rfl

@[simp, grind =] theorem annihilatorSetoid_rel_iff {a b : R} :
    (annihilatorSetoid R).r a b ↔ elemAnnihilator R a = elemAnnihilator R b := Iff.rfl

@[simp, grind =] theorem mem_annihilatorClass_iff {a x : R} :
    x ∈ annihilatorClass R a ↔ elemAnnihilator R x = elemAnnihilator R a := Iff.rfl

/-- Two elements have the same annihilator class iff they have the same annihilator ideal. -/
theorem annihilatorClass_eq_iff {a b : R} :
    annihilatorClass R a = annihilatorClass R b ↔ elemAnnihilator R a = elemAnnihilator R b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext x; simp [h]⟩
  have hb := self_mem_annihilatorClass R b
  rwa [← h, mem_annihilatorClass_iff, eq_comm] at hb

variable (R) in
/-- The annihilator class of `0` is `{0}`. -/
@[simp] theorem annihilatorClass_zero : annihilatorClass R 0 = {0} := by ext x; simp

variable (R) in
/-- The annihilator class of `1` consists of the elements with trivial annihilator ideal `⊥`. -/
theorem annihilatorClass_one : annihilatorClass R 1 = {u : R | elemAnnihilator R u = ⊥} := by
  ext u; simp

variable (R) in
/-- The annihilator class of `1` consists of all regular elements of `R`. -/
theorem annihilatorClass_one_eq_regular :
    annihilatorClass R 1 = {u : R | ∀ x : R, u * x = 0 → x = 0} := by
  ext u
  simp only [annihilatorClass_one, Set.mem_ofPred_eq, SetLike.ext_iff, mem_elemAnnihilator_iff,
    Ideal.mem_bot]
  exact forall_congr' fun x ↦ ⟨fun h ↦ h.mp, fun h ↦ ⟨h, fun hx ↦ hx ▸ mul_zero u⟩⟩

/-- If `a` is a nonzero zero divisor, `annihilatorClass R a` is contained in
`Ring.nonZeroZeroDivisors R`. -/
theorem annihilatorClass_subset_nonZeroZeroDivisors {a : R} (ha : a ∈ Ring.nonZeroZeroDivisors R) :
    annihilatorClass R a ⊆ Ring.nonZeroZeroDivisors R := by
  intro x hx
  rw [mem_annihilatorClass_iff] at hx
  obtain ⟨ha0, s, hs0, has⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp ha
  refine Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨fun hx0 ↦ ha0 ?_, s, hs0, ?_⟩
  · subst hx0; rw [elemAnnihilator_zero] at hx; exact elemAnnihilator_eq_top_iff.mp hx.symm
  · rwa [← mem_elemAnnihilator_iff, hx, mem_elemAnnihilator_iff]

/-- Every annihilator ideal is a union of annihilator classes. -/
theorem annihilatorClass_subset_elemAnnihilator {a x : R} (hx : x ∈ elemAnnihilator R a) :
    annihilatorClass R x ⊆ (elemAnnihilator R a : Set R) := fun _ hy ↦ by
  rwa [SetLike.mem_coe, mem_elemAnnihilator_comm, mem_annihilatorClass_iff.mp hy,
    ← mem_elemAnnihilator_comm]

/-- `annihilatorClass R a` is a subsingleton iff it equals `{a}`. -/
theorem annihilatorClass_subsingleton_iff_eq_singleton {a : R} :
    (annihilatorClass R a).Subsingleton ↔ annihilatorClass R a = {a} :=
  ⟨fun h ↦ h.eq_singleton_of_mem (self_mem_annihilatorClass R a),
    fun h ↦ h ▸ Set.subsingleton_singleton⟩

/-- `annihilatorClass R a` has `Set.ncard = 1` iff it is a subsingleton. -/
theorem annihilatorClass_ncard_eq_one_iff {a : R} :
    (annihilatorClass R a).ncard = 1 ↔ (annihilatorClass R a).Subsingleton := by
  rw [Set.ncard_eq_one]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ Set.subsingleton_singleton,
    fun h ↦ ⟨a, annihilatorClass_subsingleton_iff_eq_singleton.mp h⟩⟩

end ElemAnnihilatorImplicit

/-- In a commutative Artinian ring `R`, the annihilator class of `1` is the set of units of `R`. -/
theorem annihilatorClass_one_of_isArtinianRing (R : Type*) [CommRing R] [IsArtinianRing R] :
    annihilatorClass R 1 = {u : R | IsUnit u} := by
  ext u
  rw [annihilatorClass_one_eq_regular, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    IsArtinianRing.isUnit_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  simp_rw [mul_comm _ u]

/-! ### 2. Associate Classes, Refinement, and Product Formulas -/

section AssociateClassExplicit
variable (R : Type*) [CommMonoidWithZero R]

/-- The associate class $[a]_A = \{x \in R \mid \mathrm{Associated}\; a\; x\}$ of $a \in R$. -/
def associateClass (a : R) : Set R := {x : R | Associated a x}

theorem associateClass_def (a : R) : associateClass R a = {x : R | Associated a x} := rfl

/-- Every element belongs to its own associate class. -/
@[simp] theorem self_mem_associateClass (a : R) : a ∈ associateClass R a := Associated.refl a

/-- Every associate class is nonempty. -/
theorem associateClass_nonempty (a : R) : (associateClass R a).Nonempty :=
  ⟨a, self_mem_associateClass R a⟩

end AssociateClassExplicit

section AssociateClassImplicit
variable {R : Type*} [CommMonoidWithZero R]

@[simp, grind =] theorem mem_associateClass_iff {a x : R} :
    x ∈ associateClass R a ↔ Associated a x := Iff.rfl

variable (R) in
/-- The associate class of `0` is `{0}`. -/
@[simp] theorem associateClass_zero : associateClass R 0 = {0} := by ext x; simp [Associated.comm]

variable (R) in
/-- The associate class of `1` is the set of units of `R`. -/
theorem associateClass_one : associateClass R 1 = {x : R | IsUnit x} := by
  ext x; simp [Associated.comm]

/-- An element `x` lies in `associateClass R a` iff `u * a = x` for some unit `u : Rˣ`. -/
theorem mem_associateClass_iff_exists_unit {a x : R} :
    x ∈ associateClass R a ↔ ∃ u : Rˣ, (u : R) * a = x :=
  exists_congr fun _ ↦ by rw [mul_comm]

/-- Two elements have equal associate classes iff they are associated. -/
theorem associateClass_eq_iff {a b : R} :
    associateClass R a = associateClass R b ↔ Associated a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hb := self_mem_associateClass R b; rwa [← h, mem_associateClass_iff] at hb
  · ext x; exact ⟨h.symm.trans, h.trans⟩

/-- If `a` is a nonzero zero divisor, `associateClass R a` lies in `Ring.nonZeroZeroDivisors R`. -/
theorem associateClass_subset_nonZeroZeroDivisors {a : R} (ha : a ∈ Ring.nonZeroZeroDivisors R) :
    associateClass R a ⊆ Ring.nonZeroZeroDivisors R := by
  rintro x ⟨u, rfl⟩
  obtain ⟨ha0, s, hs0, has⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp ha
  exact Ring.mem_nonZeroZeroDivisors_iff.mpr
    ⟨fun h ↦ ha0 (u.isUnit.mul_left_eq_zero.mp h), s, hs0, by rw [mul_right_comm, has, zero_mul]⟩

end AssociateClassImplicit

section Refinement
variable {R : Type*} [CommSemiring R]

/-- Associated elements in a commutative semiring have identical annihilator ideals. -/
theorem elemAnnihilator_eq_of_associated {a b : R} (h : Associated a b) :
    elemAnnihilator R a = elemAnnihilator R b := by
  obtain ⟨u, rfl⟩ := h; exact (elemAnnihilator_mul_of_isUnit_right a u.isUnit).symm

/-- Being associated implies `AnnihilatorEquiv` ($a \sim b \Rightarrow a \approx b$). -/
theorem annihilatorEquiv_of_associated {a b : R} (h : Associated a b) : AnnihilatorEquiv R a b :=
  elemAnnihilator_eq_of_associated h

/-- Every associate class is contained in the corresponding annihilator class. -/
theorem associateClass_subset_annihilatorClass (a : R) :
    associateClass R a ⊆ annihilatorClass R a :=
  fun _ hx ↦ (elemAnnihilator_eq_of_associated hx).symm

/-- Every annihilator ideal is closed under associate classes. -/
theorem associateClass_subset_elemAnnihilator {a x : R} (hx : x ∈ elemAnnihilator R a) :
    associateClass R x ⊆ (elemAnnihilator R a : Set R) :=
  (associateClass_subset_annihilatorClass x).trans (annihilatorClass_subset_elemAnnihilator hx)

end Refinement

section ProductFormulas

/-- Coordinatewise characterization of `elemAnnihilator` in an indexed product. -/
theorem mem_elemAnnihilator_pi_iff {ι : Type*} {T : ι → Type*} [∀ i, CommSemiring (T i)]
    {a x : ∀ i, T i} :
    x ∈ elemAnnihilator (∀ i, T i) a ↔ ∀ i, x i ∈ elemAnnihilator (T i) (a i) := by
  simp [funext_iff]

/-- Coordinatewise characterization of `AnnihilatorEquiv` in an indexed product. -/
theorem annihilatorEquiv_pi_iff {ι : Type*} {T : ι → Type*} [∀ i, CommSemiring (T i)]
    {a b : ∀ i, T i} :
    AnnihilatorEquiv (∀ i, T i) a b ↔ ∀ i, AnnihilatorEquiv (T i) (a i) (b i) := by
  rw [annihilatorEquiv_iff, SetLike.ext_iff]
  simp_rw [mem_elemAnnihilator_pi_iff, mem_elemAnnihilator_iff, annihilatorEquiv_iff,
    SetLike.ext_iff, mem_elemAnnihilator_iff]
  refine ⟨fun h i xᵢ ↦ ?_, fun h x ↦ forall_congr' fun i ↦ h i (x i)⟩
  classical
  have hx := h (Function.update 0 i xᵢ)
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · have h1 : ∀ j, a j * Function.update (0 : ∀ k, T k) i xᵢ j = 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ha
      · simp [hji]
    simpa using hx.mp h1 i
  · have h2 : ∀ j, b j * Function.update (0 : ∀ k, T k) i xᵢ j = 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hb
      · simp [hji]
    simpa using hx.mpr h2 i

/-- Coordinatewise characterization of `AnnihilatorEquiv` in a binary product `R × S`. -/
theorem annihilatorEquiv_prod_iff {R S : Type*} [CommSemiring R] [CommSemiring S] {p q : R × S} :
    AnnihilatorEquiv (R × S) p q ↔
      AnnihilatorEquiv R p.1 q.1 ∧ AnnihilatorEquiv S p.2 q.2 := by
  simp only [annihilatorEquiv_iff, SetLike.ext_iff, mem_elemAnnihilator_iff, Prod.forall,
    Prod.ext_iff, Prod.mul_def, Prod.fst_zero, Prod.snd_zero]
  exact ⟨fun h ↦ ⟨fun x ↦ by simpa using h x 0, fun y ↦ by simpa using h 0 y⟩,
    fun ⟨h1, h2⟩ x y ↦ and_congr (h1 x) (h2 y)⟩

/-- Coordinatewise characterization of `associateClass` membership in an indexed product. -/
theorem mem_associateClass_pi_iff {ι : Type*} {T : ι → Type*} [∀ i, CommMonoidWithZero (T i)]
    {a b : ∀ i, T i} :
    b ∈ associateClass (∀ i, T i) a ↔ ∀ i, b i ∈ associateClass (T i) (a i) := by
  simp only [mem_associateClass_iff, Associated, funext_iff]
  refine ⟨fun ⟨u, hu⟩ i ↦ ⟨⟨(u : ∀ j, T j) i, (↑u⁻¹ : ∀ j, T j) i,
    congrFun u.val_inv i, congrFun u.inv_val i⟩, hu i⟩, fun h ↦ ?_⟩
  choose u hu using h
  exact ⟨⟨fun i ↦ (u i : T i), fun i ↦ (↑(u i)⁻¹ : T i),
    funext fun i ↦ (u i).val_inv, funext fun i ↦ (u i).inv_val⟩, hu⟩

/-- Coordinatewise characterization of `associateClass` membership in a binary product `R × S`. -/
theorem mem_associateClass_prod_iff {R S : Type*} [CommMonoidWithZero R] [CommMonoidWithZero S]
    {p q : R × S} :
    q ∈ associateClass (R × S) p ↔
      q.1 ∈ associateClass R p.1 ∧ q.2 ∈ associateClass S p.2 := by
  simp only [mem_associateClass_iff, Associated, Prod.ext_iff, Prod.mul_def]
  exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨⟨(MulEquiv.prodUnits u).1, h1⟩, ⟨(MulEquiv.prodUnits u).2, h2⟩⟩,
    fun ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ ↦ ⟨MulEquiv.prodUnits.symm (u1, u2), h1, h2⟩⟩

end ProductFormulas

/-! ### 3. Compressed Zero-Divisor Graph $\Gamma_E(R)$ and Associate Class Graph $\Gamma_A(R)$ -/

section CompressedAndAssociateExplicit
variable (R : Type*) [CommSemiring R]

/-- The annihilator equivalence setoid restricted to `Ring.nonZeroZeroDivisors R`. -/
def zdsAnnihilatorSetoid : Setoid (Ring.nonZeroZeroDivisors R) where
  r x y := elemAnnihilator R x.1 = elemAnnihilator R y.1
  iseqv := by exact ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

theorem zdsAnnihilatorSetoid_def (x y : Ring.nonZeroZeroDivisors R) :
    (zdsAnnihilatorSetoid R).r x y = (elemAnnihilator R x.1 = elemAnnihilator R y.1) := rfl

/-- The vertex type $V(\Gamma_E(R)) = Z^*(R) / {\approx}$ of the compressed zero-divisor graph. -/
def CompressedVertex : Type _ := Quotient (zdsAnnihilatorSetoid R)

theorem compressedVertex_def : CompressedVertex R = Quotient (zdsAnnihilatorSetoid R) := rfl

/-- The natural compression map $\eta : Z^*(R) \to V(\Gamma_E(R))$, sending $a \mapsto [a]_E$. -/
def toCompressedVertex (x : Ring.nonZeroZeroDivisors R) : CompressedVertex R :=
  Quotient.mk (zdsAnnihilatorSetoid R) x

theorem toCompressedVertex_def (x : Ring.nonZeroZeroDivisors R) :
    toCompressedVertex R x = Quotient.mk (zdsAnnihilatorSetoid R) x := rfl

/-- Surjectivity of `toCompressedVertex R`. -/
theorem toCompressedVertex_surjective : Function.Surjective (toCompressedVertex R) :=
  Quotient.mk_surjective

/-- The associate equivalence setoid restricted to `Ring.nonZeroZeroDivisors R`. -/
def zdsAssociateSetoid : Setoid (Ring.nonZeroZeroDivisors R) where
  r x y := Associated x.1 y.1
  iseqv := by exact ⟨fun _ ↦ Associated.refl _, Associated.symm, Associated.trans⟩

theorem zdsAssociateSetoid_def (x y : Ring.nonZeroZeroDivisors R) :
    (zdsAssociateSetoid R).r x y = Associated x.1 y.1 := rfl

/-- The vertex type $V(\Gamma_A(R)) = Z^*(R) / {\sim}$ of the associate class graph. -/
def AssociateVertex : Type _ := Quotient (zdsAssociateSetoid R)

theorem associateVertex_def : AssociateVertex R = Quotient (zdsAssociateSetoid R) := rfl

/-- The natural quotient map $\psi : Z^*(R) \to V(\Gamma_A(R))$, sending $a \mapsto [a]_A$. -/
def toAssociateVertex (x : Ring.nonZeroZeroDivisors R) : AssociateVertex R :=
  Quotient.mk (zdsAssociateSetoid R) x

theorem toAssociateVertex_def (x : Ring.nonZeroZeroDivisors R) :
    toAssociateVertex R x = Quotient.mk (zdsAssociateSetoid R) x := rfl

/-- Surjectivity of `toAssociateVertex R`. -/
theorem toAssociateVertex_surjective : Function.Surjective (toAssociateVertex R) :=
  Quotient.mk_surjective

end CompressedAndAssociateExplicit

section CompressedAndAssociateGraphs
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp, grind =] theorem zdsAnnihilatorSetoid_rel_iff {x y : Ring.nonZeroZeroDivisors R} :
    (zdsAnnihilatorSetoid R).r x y ↔ elemAnnihilator R x.1 = elemAnnihilator R y.1 := Iff.rfl

/-- Quotient induction principle for `CompressedVertex R`. -/
@[elab_as_elim] theorem CompressedVertex.ind {motive : CompressedVertex R → Prop}
    (mk : ∀ x : Ring.nonZeroZeroDivisors R, motive (toCompressedVertex R x))
    (u : CompressedVertex R) : motive u := Quotient.inductionOn u mk

@[simp, grind =] theorem toCompressedVertex_eq_iff {x y : Ring.nonZeroZeroDivisors R} :
    toCompressedVertex R x = toCompressedVertex R y ↔
      elemAnnihilator R x.1 = elemAnnihilator R y.1 := Quotient.eq

variable (R) in
/-- When `Ring.nonZeroZeroDivisors R` is empty, `CompressedVertex R` is empty. -/
instance instIsEmptyCompressedVertex [IsEmpty (Ring.nonZeroZeroDivisors R)] :
    IsEmpty (CompressedVertex R) := ⟨fun u ↦ CompressedVertex.ind isEmptyElim u⟩

variable (R) in
/-- When `Ring.nonZeroZeroDivisors R` is nonempty, `CompressedVertex R` is nonempty. -/
instance instNonemptyCompressedVertex [Nonempty (Ring.nonZeroZeroDivisors R)] :
    Nonempty (CompressedVertex R) := Nonempty.map (toCompressedVertex R) inferInstance

variable (R) in
/-- When `Ring.nonZeroZeroDivisors R` is finite, `CompressedVertex R` is finite. -/
instance instFiniteCompressedVertex [Finite (Ring.nonZeroZeroDivisors R)] :
    Finite (CompressedVertex R) :=
  Finite.of_surjective (toCompressedVertex R) (toCompressedVertex_surjective R)

/-- The well-defined annihilator ideal attached to a compressed vertex `[x]_E`. -/
def compressedVertexAnnihilator (u : CompressedVertex R) : Ideal R :=
  Quotient.liftOn u (fun x ↦ elemAnnihilator R x.1) fun _ _ h ↦ h

theorem compressedVertexAnnihilator_def (u : CompressedVertex R) :
    compressedVertexAnnihilator u =
      Quotient.liftOn u (fun x ↦ elemAnnihilator R x.1) fun _ _ h ↦ h := rfl

@[simp, grind =] theorem compressedVertexAnnihilator_mk (x : Ring.nonZeroZeroDivisors R) :
    compressedVertexAnnihilator (toCompressedVertex R x) = elemAnnihilator R x.1 := rfl

variable (R) in
/-- Distinct compressed vertices have distinct annihilator ideals. -/
theorem compressedVertexAnnihilator_injective :
    Function.Injective (compressedVertexAnnihilator (R := R)) := by
  intro u v h
  induction u using CompressedVertex.ind with | mk x =>
  induction v using CompressedVertex.ind with | mk y =>
  exact toCompressedVertex_eq_iff.mpr h

private lemma mul_eq_zero_iff_of_elemAnnihilator_eq {x₁ x₂ y₁ y₂ : R}
    (hx : elemAnnihilator R x₁ = elemAnnihilator R x₂)
    (hy : elemAnnihilator R y₁ = elemAnnihilator R y₂) :
    x₁ * y₁ = 0 ↔ x₂ * y₂ = 0 := by
  rw [← mem_elemAnnihilator_iff, hx, mem_elemAnnihilator_iff, mul_comm,
    ← mem_elemAnnihilator_iff, hy, mem_elemAnnihilator_iff, mul_comm]

variable (R) in
/-- The compressed zero-divisor graph $\Gamma_E(R)$ on `CompressedVertex R`. -/
def compressedZeroDivisorGraph : SimpleGraph (CompressedVertex R) where
  Adj := Quotient.lift₂
    (fun x y : Ring.nonZeroZeroDivisors R ↦
      elemAnnihilator R x.1 ≠ elemAnnihilator R y.1 ∧ x.1 * y.1 = 0)
    (by
      intro _ _ _ _ hx hy
      exact propext <| and_congr (by rw [hx, hy]) (mul_eq_zero_iff_of_elemAnnihilator_eq hx hy))
  symm := ⟨by
    intro u v
    induction u using CompressedVertex.ind with | mk x =>
    induction v using CompressedVertex.ind with | mk y =>
    exact fun ⟨hne, hmul⟩ ↦ ⟨hne.symm, mul_comm y.1 x.1 ▸ hmul⟩⟩
  loopless := ⟨by
    intro u; induction u using CompressedVertex.ind with | mk x => exact fun ⟨hne, _⟩ ↦ hne rfl⟩

variable (R) in
theorem compressedZeroDivisorGraph_def (x y : Ring.nonZeroZeroDivisors R) :
    (compressedZeroDivisorGraph R).Adj (toCompressedVertex R x) (toCompressedVertex R y) =
      (elemAnnihilator R x.1 ≠ elemAnnihilator R y.1 ∧ x.1 * y.1 = 0) := rfl

@[simp, grind =] theorem compressedZeroDivisorGraph_adj_mk {x y : Ring.nonZeroZeroDivisors R} :
    (compressedZeroDivisorGraph R).Adj (toCompressedVertex R x) (toCompressedVertex R y) ↔
      elemAnnihilator R x.1 ≠ elemAnnihilator R y.1 ∧ x.1 * y.1 = 0 := Iff.rfl

/-- Adjacency of representatives in `compressedZeroDivisorGraph R` via vertex distinctness. -/
theorem compressedZeroDivisorGraph_adj_mk_iff_ne {x y : Ring.nonZeroZeroDivisors R} :
    (compressedZeroDivisorGraph R).Adj (toCompressedVertex R x) (toCompressedVertex R y) ↔
      toCompressedVertex R x ≠ toCompressedVertex R y ∧ x.1 * y.1 = 0 := by
  rw [compressedZeroDivisorGraph_adj_mk, ne_eq, ← toCompressedVertex_eq_iff]

/-- A ring isomorphism `e : R ≃+* S` induces
`compressedZeroDivisorGraph R ≃g compressedZeroDivisorGraph S`. -/
def compressedZeroDivisorGraphIso (e : R ≃+* S) :
    compressedZeroDivisorGraph R ≃g compressedZeroDivisorGraph S where
  toFun := Quotient.map' (s₁ := zdsAnnihilatorSetoid R) (s₂ := zdsAnnihilatorSetoid S)
    e.zeroDivisorGraphIso (by intro _ _ h; exact (elemAnnihilator_map_eq_iff e).mpr h)
  invFun := Quotient.map' (s₁ := zdsAnnihilatorSetoid S) (s₂ := zdsAnnihilatorSetoid R)
    e.symm.zeroDivisorGraphIso (by intro _ _ h; exact (elemAnnihilator_map_eq_iff e.symm).mpr h)
  left_inv u := by
    induction u using CompressedVertex.ind with | mk x =>
    exact congrArg (toCompressedVertex R) (Subtype.ext (e.symm_apply_apply x.1))
  right_inv v := by
    induction v using CompressedVertex.ind with | mk y =>
    exact congrArg (toCompressedVertex S) (Subtype.ext (e.apply_symm_apply y.1))
  map_rel_iff' {u v} := by
    induction u using CompressedVertex.ind with | mk x =>
    induction v using CompressedVertex.ind with | mk y =>
    change (compressedZeroDivisorGraph S).Adj
      (toCompressedVertex S (e.zeroDivisorGraphIso x))
      (toCompressedVertex S (e.zeroDivisorGraphIso y)) ↔ _
    rw [compressedZeroDivisorGraph_adj_mk, compressedZeroDivisorGraph_adj_mk,
      RingEquiv.zeroDivisorGraphIso_apply, RingEquiv.zeroDivisorGraphIso_apply,
      ne_eq, elemAnnihilator_map_eq_iff e, ← map_mul, map_eq_zero_iff e e.injective]

theorem compressedZeroDivisorGraphIso_def (e : R ≃+* S) (x : Ring.nonZeroZeroDivisors R) :
    compressedZeroDivisorGraphIso e (toCompressedVertex R x) =
      toCompressedVertex S (e.zeroDivisorGraphIso x) := rfl

@[simp, grind =] theorem compressedZeroDivisorGraphIso_apply (e : R ≃+* S)
    (x : Ring.nonZeroZeroDivisors R) :
    compressedZeroDivisorGraphIso e (toCompressedVertex R x) =
      toCompressedVertex S (e.zeroDivisorGraphIso x) := rfl

@[simp, grind =] theorem compressedZeroDivisorGraphIso_symm_apply (e : R ≃+* S)
    (y : Ring.nonZeroZeroDivisors S) :
    (compressedZeroDivisorGraphIso e).symm (toCompressedVertex S y) =
      toCompressedVertex R (e.symm.zeroDivisorGraphIso y) := rfl

@[simp, grind =] theorem zdsAssociateSetoid_rel_iff {x y : Ring.nonZeroZeroDivisors R} :
    (zdsAssociateSetoid R).r x y ↔ Associated x.1 y.1 := Iff.rfl

/-- Quotient induction principle for `AssociateVertex R`. -/
@[elab_as_elim] theorem AssociateVertex.ind {motive : AssociateVertex R → Prop}
    (mk : ∀ x : Ring.nonZeroZeroDivisors R, motive (toAssociateVertex R x))
    (u : AssociateVertex R) : motive u := Quotient.inductionOn u mk

@[simp, grind =] theorem toAssociateVertex_eq_iff {x y : Ring.nonZeroZeroDivisors R} :
    toAssociateVertex R x = toAssociateVertex R y ↔ Associated x.1 y.1 := Quotient.eq

variable (R) in
/-- When `Ring.nonZeroZeroDivisors R` is empty, `AssociateVertex R` is empty. -/
instance instIsEmptyAssociateVertex [IsEmpty (Ring.nonZeroZeroDivisors R)] :
    IsEmpty (AssociateVertex R) := ⟨fun u ↦ AssociateVertex.ind isEmptyElim u⟩

variable (R) in
/-- When `Ring.nonZeroZeroDivisors R` is nonempty, `AssociateVertex R` is nonempty. -/
instance instNonemptyAssociateVertex [Nonempty (Ring.nonZeroZeroDivisors R)] :
    Nonempty (AssociateVertex R) := Nonempty.map (toAssociateVertex R) inferInstance

variable (R) in
/-- When `Ring.nonZeroZeroDivisors R` is finite, `AssociateVertex R` is finite. -/
instance instFiniteAssociateVertex [Finite (Ring.nonZeroZeroDivisors R)] :
    Finite (AssociateVertex R) :=
  Finite.of_surjective (toAssociateVertex R) (toAssociateVertex_surjective R)

variable (R) in
/-- The associate class graph $\Gamma_A(R)$ on `AssociateVertex R`. -/
def associateClassGraph : SimpleGraph (AssociateVertex R) where
  Adj := Quotient.lift₂
    (fun x y : Ring.nonZeroZeroDivisors R ↦ ¬ Associated x.1 y.1 ∧ x.1 * y.1 = 0)
    (by
      intro _ _ _ _ hx hy
      exact propext <| and_congr
        (not_congr ⟨fun h ↦ hx.symm.trans (h.trans hy), fun h ↦ hx.trans (h.trans hy.symm)⟩)
        (mul_eq_zero_iff_of_elemAnnihilator_eq
          (elemAnnihilator_eq_of_associated hx) (elemAnnihilator_eq_of_associated hy)))
  symm := ⟨by
    intro u v
    induction u using AssociateVertex.ind with | mk x =>
    induction v using AssociateVertex.ind with | mk y =>
    exact fun ⟨hn, hmul⟩ ↦ ⟨fun h ↦ hn h.symm, mul_comm y.1 x.1 ▸ hmul⟩⟩
  loopless := ⟨by
    intro u
    induction u using AssociateVertex.ind with | mk x => exact fun ⟨hn, _⟩ ↦ hn (Associated.refl _)⟩

variable (R) in
theorem associateClassGraph_def (x y : Ring.nonZeroZeroDivisors R) :
    (associateClassGraph R).Adj (toAssociateVertex R x) (toAssociateVertex R y) =
      (¬ Associated x.1 y.1 ∧ x.1 * y.1 = 0) := rfl

@[simp, grind =] theorem associateClassGraph_adj_mk {x y : Ring.nonZeroZeroDivisors R} :
    (associateClassGraph R).Adj (toAssociateVertex R x) (toAssociateVertex R y) ↔
      ¬ Associated x.1 y.1 ∧ x.1 * y.1 = 0 := Iff.rfl

/-- Adjacency of representatives in `associateClassGraph R` via vertex distinctness. -/
theorem associateClassGraph_adj_mk_iff_ne {x y : Ring.nonZeroZeroDivisors R} :
    (associateClassGraph R).Adj (toAssociateVertex R x) (toAssociateVertex R y) ↔
      toAssociateVertex R x ≠ toAssociateVertex R y ∧ x.1 * y.1 = 0 := by
  rw [associateClassGraph_adj_mk, ne_eq, toAssociateVertex_eq_iff]

private lemma associated_map_iff (e : R ≃+* S) {a b : R} :
    Associated (e a) (e b) ↔ Associated a b :=
  ⟨fun h ↦ by simpa using h.map e.symm.toMonoidHom, fun h ↦ h.map e.toMonoidHom⟩

/-- A ring isomorphism `e : R ≃+* S` induces `associateClassGraph R ≃g associateClassGraph S`. -/
def associateClassGraphIso (e : R ≃+* S) :
    associateClassGraph R ≃g associateClassGraph S where
  toFun := Quotient.map' (s₁ := zdsAssociateSetoid R) (s₂ := zdsAssociateSetoid S)
    e.zeroDivisorGraphIso (by intro _ _ h; exact h.map e.toMonoidHom)
  invFun := Quotient.map' (s₁ := zdsAssociateSetoid S) (s₂ := zdsAssociateSetoid R)
    e.symm.zeroDivisorGraphIso (by intro _ _ h; exact h.map e.symm.toMonoidHom)
  left_inv u := by
    induction u using AssociateVertex.ind with | mk x =>
    exact congrArg (toAssociateVertex R) (Subtype.ext (e.symm_apply_apply x.1))
  right_inv v := by
    induction v using AssociateVertex.ind with | mk y =>
    exact congrArg (toAssociateVertex S) (Subtype.ext (e.apply_symm_apply y.1))
  map_rel_iff' {u v} := by
    induction u using AssociateVertex.ind with | mk x =>
    induction v using AssociateVertex.ind with | mk y =>
    change (associateClassGraph S).Adj
      (toAssociateVertex S (e.zeroDivisorGraphIso x))
      (toAssociateVertex S (e.zeroDivisorGraphIso y)) ↔ _
    rw [associateClassGraph_adj_mk, associateClassGraph_adj_mk,
      RingEquiv.zeroDivisorGraphIso_apply, RingEquiv.zeroDivisorGraphIso_apply,
      associated_map_iff e, ← map_mul, map_eq_zero_iff e e.injective]

theorem associateClassGraphIso_def (e : R ≃+* S) (x : Ring.nonZeroZeroDivisors R) :
    associateClassGraphIso e (toAssociateVertex R x) =
      toAssociateVertex S (e.zeroDivisorGraphIso x) := rfl

@[simp, grind =] theorem associateClassGraphIso_apply (e : R ≃+* S)
    (x : Ring.nonZeroZeroDivisors R) :
    associateClassGraphIso e (toAssociateVertex R x) =
      toAssociateVertex S (e.zeroDivisorGraphIso x) := rfl

@[simp, grind =] theorem associateClassGraphIso_symm_apply (e : R ≃+* S)
    (y : Ring.nonZeroZeroDivisors S) :
    (associateClassGraphIso e).symm (toAssociateVertex S y) =
      toAssociateVertex R (e.symm.zeroDivisorGraphIso y) := rfl

end CompressedAndAssociateGraphs

/-! ### 4. Commutative Comparison Maps and Graph Isomorphism Predicate -/

section IsGraphIsoAPI
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

variable (G H) in
/-- Predicate expressing that a vertex map `f : V → W` is a graph isomorphism from `G` to `H`. -/
def IsGraphIso (f : V → W) : Prop :=
  Function.Bijective f ∧ ∀ ⦃u v : V⦄, G.Adj u v ↔ H.Adj (f u) (f v)

variable (G H) in
theorem isGraphIso_def (f : V → W) :
    IsGraphIso G H f = (Function.Bijective f ∧ ∀ ⦃u v : V⦄, G.Adj u v ↔ H.Adj (f u) (f v)) := rfl

@[simp, grind =] theorem isGraphIso_iff {f : V → W} :
    IsGraphIso G H f ↔ Function.Bijective f ∧ ∀ ⦃u v : V⦄, G.Adj u v ↔ H.Adj (f u) (f v) :=
  Iff.rfl

/-- Upgrades a proof of `IsGraphIso G H f` to a bundled graph isomorphism `G ≃g H`. -/
noncomputable def IsGraphIso.toIso {f : V → W} (hf : IsGraphIso G H f) : G ≃g H :=
  { Equiv.ofBijective f hf.1 with
    map_rel_iff' := by intro a b; exact (hf.2 (u := a) (v := b)).symm }

theorem IsGraphIso.toIso_def {f : V → W} (hf : IsGraphIso G H f) (v : V) : hf.toIso v = f v := rfl

@[simp, grind =] theorem IsGraphIso.toIso_apply {f : V → W} (hf : IsGraphIso G H f) (v : V) :
    hf.toIso v = f v := rfl

@[simp] theorem IsGraphIso.coe_toIso {f : V → W} (hf : IsGraphIso G H f) :
    (hf.toIso : V → W) = f := rfl

/-- `IsGraphIso G H f` holds iff `f` is the underlying map of some `e : G ≃g H`. -/
theorem isGraphIso_iff_exists_iso {f : V → W} : IsGraphIso G H f ↔ ∃ e : G ≃g H, (e : V → W) = f :=
  ⟨fun hf ↦ ⟨hf.toIso, rfl⟩,
    by rintro ⟨e, rfl⟩; exact ⟨e.bijective, fun _ _ ↦ e.map_adj_iff.symm⟩⟩

end IsGraphIsoAPI

section ComparisonMapsExplicit
variable (R : Type*) [CommSemiring R]

/-- The natural compression map $\varphi : V(\Gamma_A(R)) \to V(\Gamma_E(R))$, sending
$[a]_A \mapsto [a]_E$. -/
def associateToCompressed : AssociateVertex R → CompressedVertex R :=
  Quotient.lift (toCompressedVertex R) (by
    intro _ _ h; exact toCompressedVertex_eq_iff.mpr (elemAnnihilator_eq_of_associated h))

theorem associateToCompressed_def (x : Ring.nonZeroZeroDivisors R) :
    associateToCompressed R (toAssociateVertex R x) = toCompressedVertex R x := rfl

@[simp, grind =] theorem associateToCompressed_mk (x : Ring.nonZeroZeroDivisors R) :
    associateToCompressed R (toAssociateVertex R x) = toCompressedVertex R x := rfl

/-- Commutative triangle $\varphi \circ \psi = \eta$. -/
theorem associateToCompressed_comp_toAssociateVertex :
    associateToCompressed R ∘ toAssociateVertex R = toCompressedVertex R := rfl

/-- The natural comparison map `associateToCompressed R` is surjective. -/
theorem associateToCompressed_surjective : Function.Surjective (associateToCompressed R) :=
  fun u ↦ by
    obtain ⟨x, rfl⟩ := toCompressedVertex_surjective R u
    exact ⟨toAssociateVertex R x, rfl⟩

end ComparisonMapsExplicit

section ComparisonMaps
variable {R : Type*} [CommSemiring R]

/-- `associateToCompressed R` is a graph isomorphism iff it is injective. -/
theorem isGraphIso_associateToCompressed_iff_injective :
    IsGraphIso (associateClassGraph R) (compressedZeroDivisorGraph R) (associateToCompressed R) ↔
      Function.Injective (associateToCompressed R) := by
  refine ⟨fun h ↦ h.1.1, fun hinj ↦ ⟨⟨hinj, associateToCompressed_surjective R⟩, fun u v ↦ ?_⟩⟩
  induction u using AssociateVertex.ind with | mk x =>
  induction v using AssociateVertex.ind with | mk y =>
  rw [associateToCompressed_mk, associateToCompressed_mk, associateClassGraph_adj_mk_iff_ne,
    compressedZeroDivisorGraph_adj_mk_iff_ne, ← hinj.ne_iff, associateToCompressed_mk,
    associateToCompressed_mk]

/-- `associateToCompressed R` is a graph isomorphism iff equal annihilators among nonzero zero
divisors imply association. -/
theorem isGraphIso_associateToCompressed_iff_forall :
    IsGraphIso (associateClassGraph R) (compressedZeroDivisorGraph R) (associateToCompressed R) ↔
      ∀ x y : Ring.nonZeroZeroDivisors R,
        elemAnnihilator R x.1 = elemAnnihilator R y.1 → Associated x.1 y.1 := by
  rw [isGraphIso_associateToCompressed_iff_injective]
  refine ⟨fun hinj x y h ↦ toAssociateVertex_eq_iff.mp (hinj ?_), fun h u v huv ↦ ?_⟩
  · rw [associateToCompressed_mk, associateToCompressed_mk, toCompressedVertex_eq_iff]; exact h
  · induction u using AssociateVertex.ind with | mk x =>
    induction v using AssociateVertex.ind with | mk y =>
    rw [associateToCompressed_mk, associateToCompressed_mk, toCompressedVertex_eq_iff] at huv
    exact toAssociateVertex_eq_iff.mpr (h x y huv)

/-- `toCompressedVertex R` is a graph isomorphism iff it is injective. -/
theorem isGraphIso_toCompressedVertex_iff_injective :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
        (toCompressedVertex R) ↔
      Function.Injective (toCompressedVertex R) := by
  refine ⟨fun h ↦ h.1.1, fun hinj ↦ ⟨⟨hinj, toCompressedVertex_surjective R⟩, fun x y ↦ ?_⟩⟩
  rw [SimpleGraph.zeroDivisorGraph_adj, compressedZeroDivisorGraph_adj_mk_iff_ne, hinj.ne_iff]

/-- `toAssociateVertex R` is a graph isomorphism iff it is injective. -/
theorem isGraphIso_toAssociateVertex_iff_injective :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (associateClassGraph R) (toAssociateVertex R) ↔
      Function.Injective (toAssociateVertex R) := by
  refine ⟨fun h ↦ h.1.1, fun hinj ↦ ⟨⟨hinj, toAssociateVertex_surjective R⟩, fun x y ↦ ?_⟩⟩
  rw [SimpleGraph.zeroDivisorGraph_adj, associateClassGraph_adj_mk_iff_ne, hinj.ne_iff]

end ComparisonMaps

/-! ### 5. Walk Compression, Connectedness, and Diameter Bounds -/

section WalkCompression

private lemma exists_walk_le_length_of_adj_or_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W}
    (hf : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) {u v : V} (p : G.Walk u v) :
    ∃ q : H.Walk (f u) (f v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | cons hadj _ ih =>
    obtain ⟨q, hq⟩ := ih
    rcases hf hadj with heq | hadj'
    · exact ⟨q.copy heq.symm rfl, by simpa using hq.trans (Nat.le_succ _)⟩
    · exact ⟨.cons hadj' q, Nat.succ_le_succ hq⟩

private lemma edist_le_of_adj_or_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) (u v : V) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  refine le_iInf fun p : G.Walk u v ↦ ?_
  obtain ⟨q, hq⟩ := exists_walk_le_length_of_adj_or_eq hf p
  exact q.edist_le.trans (Nat.cast_le.mpr hq)

variable {R : Type*} [CommSemiring R]

private lemma toAssociateVertex_adj_or_eq ⦃x y : Ring.nonZeroZeroDivisors R⦄
    (h : (SimpleGraph.zeroDivisorGraph R).Adj x y) :
    toAssociateVertex R x = toAssociateVertex R y ∨
      (associateClassGraph R).Adj (toAssociateVertex R x) (toAssociateVertex R y) := by
  by_cases heq : toAssociateVertex R x = toAssociateVertex R y
  · exact Or.inl heq
  · exact Or.inr (associateClassGraph_adj_mk_iff_ne.mpr
      ⟨heq, (SimpleGraph.zeroDivisorGraph_adj.mp h).2⟩)

private lemma toCompressedVertex_adj_or_eq ⦃x y : Ring.nonZeroZeroDivisors R⦄
    (h : (SimpleGraph.zeroDivisorGraph R).Adj x y) :
    toCompressedVertex R x = toCompressedVertex R y ∨
      (compressedZeroDivisorGraph R).Adj (toCompressedVertex R x) (toCompressedVertex R y) := by
  by_cases heq : toCompressedVertex R x = toCompressedVertex R y
  · exact Or.inl heq
  · exact Or.inr (compressedZeroDivisorGraph_adj_mk_iff_ne.mpr
      ⟨heq, (SimpleGraph.zeroDivisorGraph_adj.mp h).2⟩)

private lemma associateToCompressed_adj_or_eq ⦃u v : AssociateVertex R⦄
    (h : (associateClassGraph R).Adj u v) :
    associateToCompressed R u = associateToCompressed R v ∨
      (compressedZeroDivisorGraph R).Adj
        (associateToCompressed R u) (associateToCompressed R v) := by
  induction u using AssociateVertex.ind with | mk x =>
  induction v using AssociateVertex.ind with | mk y =>
  rw [associateToCompressed_mk, associateToCompressed_mk]
  by_cases heq : toCompressedVertex R x = toCompressedVertex R y
  · exact Or.inl heq
  · exact Or.inr (compressedZeroDivisorGraph_adj_mk_iff_ne.mpr
      ⟨heq, (associateClassGraph_adj_mk.mp h).2⟩)

/-- Every walk in `SimpleGraph.zeroDivisorGraph R` compresses to a walk of no greater length in
`associateClassGraph R`. -/
theorem exists_walk_associateClassGraph_le_length {x y : Ring.nonZeroZeroDivisors R}
    (p : (SimpleGraph.zeroDivisorGraph R).Walk x y) :
    ∃ q : (associateClassGraph R).Walk (toAssociateVertex R x) (toAssociateVertex R y),
      q.length ≤ p.length :=
  exists_walk_le_length_of_adj_or_eq toAssociateVertex_adj_or_eq p

/-- Every walk in `SimpleGraph.zeroDivisorGraph R` compresses to a walk of no greater length in
`compressedZeroDivisorGraph R`. -/
theorem exists_walk_compressedZeroDivisorGraph_le_length {x y : Ring.nonZeroZeroDivisors R}
    (p : (SimpleGraph.zeroDivisorGraph R).Walk x y) :
    ∃ q : (compressedZeroDivisorGraph R).Walk (toCompressedVertex R x) (toCompressedVertex R y),
      q.length ≤ p.length :=
  exists_walk_le_length_of_adj_or_eq toCompressedVertex_adj_or_eq p

/-- Extended distance in `associateClassGraph R` is at most that in `zeroDivisorGraph R`. -/
theorem associateClassGraph_edist_le_edist (x y : Ring.nonZeroZeroDivisors R) :
    (associateClassGraph R).edist (toAssociateVertex R x) (toAssociateVertex R y) ≤
      (SimpleGraph.zeroDivisorGraph R).edist x y :=
  edist_le_of_adj_or_eq toAssociateVertex_adj_or_eq x y

/-- Extended distance in `compressedZeroDivisorGraph R` is at most that in `zeroDivisorGraph R`. -/
theorem compressedZeroDivisorGraph_edist_le_edist (x y : Ring.nonZeroZeroDivisors R) :
    (compressedZeroDivisorGraph R).edist (toCompressedVertex R x) (toCompressedVertex R y) ≤
      (SimpleGraph.zeroDivisorGraph R).edist x y :=
  edist_le_of_adj_or_eq toCompressedVertex_adj_or_eq x y

/-- Extended distance in `compressedZeroDivisorGraph R` is at most extended distance in
`associateClassGraph R`. -/
theorem compressedZeroDivisorGraph_edist_le_associateClassGraph_edist (u v : AssociateVertex R) :
    (compressedZeroDivisorGraph R).edist (associateToCompressed R u) (associateToCompressed R v) ≤
      (associateClassGraph R).edist u v :=
  edist_le_of_adj_or_eq associateToCompressed_adj_or_eq u v

end WalkCompression

section ConnectivityAndDiameter
variable (R : Type*) [CommSemiring R]

/-- Any two vertices in `associateClassGraph R` lie at extended distance at most `3`. -/
theorem associateClassGraph_edist_le_three (u v : AssociateVertex R) :
    (associateClassGraph R).edist u v ≤ 3 := by
  induction u using AssociateVertex.ind with | mk x =>
  induction v using AssociateVertex.ind with | mk y =>
  exact (associateClassGraph_edist_le_edist x y).trans
    (SimpleGraph.zeroDivisorGraph_edist_le_three R x y)

/-- `associateClassGraph R` is preconnected for every commutative semiring `R`. -/
theorem associateClassGraph_preconnected : (associateClassGraph R).Preconnected := fun u v ↦
  SimpleGraph.reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (by decide) (associateClassGraph_edist_le_three R u v)

/-- `associateClassGraph R` is connected whenever `R` has at least one nonzero zero divisor. -/
theorem associateClassGraph_connected [Nonempty (Ring.nonZeroZeroDivisors R)] :
    (associateClassGraph R).Connected := ⟨associateClassGraph_preconnected R⟩

/-- The extended diameter of `associateClassGraph R` is at most `3`. -/
theorem associateClassGraph_ediam_le_three : (associateClassGraph R).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (associateClassGraph_edist_le_three R)

/-- The diameter of `associateClassGraph R` is at most `3`. -/
theorem associateClassGraph_diam_le_three : (associateClassGraph R).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (associateClassGraph_ediam_le_three R)

/-- In `associateClassGraph R`, the `ℕ`-valued distance casts to `edist`. -/
theorem natCast_dist_associateClassGraph (u v : AssociateVertex R) :
    ((associateClassGraph R).dist u v : ℕ∞) = (associateClassGraph R).edist u v :=
  (associateClassGraph_preconnected R u v).coe_dist_eq_edist

/-- In `associateClassGraph R`, the `ℕ`-valued diameter casts to `ediam`. -/
theorem natCast_diam_associateClassGraph :
    ((associateClassGraph R).diam : ℕ∞) = (associateClassGraph R).ediam :=
  SimpleGraph.natCast_diam_eq_ediam_iff.mpr <|
    ne_top_of_le_ne_top (by decide) (associateClassGraph_ediam_le_three R)

/-- Any two vertices in `compressedZeroDivisorGraph R` lie at extended distance at most `3`. -/
theorem compressedZeroDivisorGraph_edist_le_three (u v : CompressedVertex R) :
    (compressedZeroDivisorGraph R).edist u v ≤ 3 := by
  induction u using CompressedVertex.ind with | mk x =>
  induction v using CompressedVertex.ind with | mk y =>
  exact (compressedZeroDivisorGraph_edist_le_edist x y).trans
    (SimpleGraph.zeroDivisorGraph_edist_le_three R x y)

/-- `compressedZeroDivisorGraph R` is preconnected for every commutative semiring `R`. -/
theorem compressedZeroDivisorGraph_preconnected :
    (compressedZeroDivisorGraph R).Preconnected := fun u v ↦
  SimpleGraph.reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (by decide) (compressedZeroDivisorGraph_edist_le_three R u v)

/-- `compressedZeroDivisorGraph R` is connected whenever `R` has at least one nonzero zero
divisor. -/
theorem compressedZeroDivisorGraph_connected [Nonempty (Ring.nonZeroZeroDivisors R)] :
    (compressedZeroDivisorGraph R).Connected := ⟨compressedZeroDivisorGraph_preconnected R⟩

/-- The extended diameter of `compressedZeroDivisorGraph R` is at most `3`. -/
theorem compressedZeroDivisorGraph_ediam_le_three : (compressedZeroDivisorGraph R).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (compressedZeroDivisorGraph_edist_le_three R)

/-- The diameter of `compressedZeroDivisorGraph R` is at most `3`. -/
theorem compressedZeroDivisorGraph_diam_le_three : (compressedZeroDivisorGraph R).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (compressedZeroDivisorGraph_ediam_le_three R)

/-- In `compressedZeroDivisorGraph R`, the `ℕ`-valued distance casts to `edist`. -/
theorem natCast_dist_compressedZeroDivisorGraph (u v : CompressedVertex R) :
    ((compressedZeroDivisorGraph R).dist u v : ℕ∞) = (compressedZeroDivisorGraph R).edist u v :=
  (compressedZeroDivisorGraph_preconnected R u v).coe_dist_eq_edist

/-- In `compressedZeroDivisorGraph R`, the `ℕ`-valued diameter casts to `ediam`. -/
theorem natCast_diam_compressedZeroDivisorGraph :
    ((compressedZeroDivisorGraph R).diam : ℕ∞) = (compressedZeroDivisorGraph R).ediam :=
  SimpleGraph.natCast_diam_eq_ediam_iff.mpr <|
    ne_top_of_le_ne_top (by decide) (compressedZeroDivisorGraph_ediam_le_three R)

end ConnectivityAndDiameter

/-! ### 6. Graph Boundary, Core, and Core-Dominating Set -/

section BoundaryCoreDominatingExplicit
variable {V : Type*} (G : SimpleGraph V)

/-- The boundary $B(G) = \{x \in V \mid \exists y \in V,\; \mathrm{edist}_G(x, y) = 3\}$. -/
def graphBoundary : Set V := {x : V | ∃ y : V, G.edist x y = 3}

theorem graphBoundary_def : graphBoundary G = {x : V | ∃ y : V, G.edist x y = 3} := rfl

/-- The core $C(G) = V \setminus B(G)$ of a simple graph $G$. -/
def graphCore : Set V := Set.univ \ graphBoundary G

theorem graphCore_def : graphCore G = Set.univ \ graphBoundary G := rfl

/-- `graphCore G` and `graphBoundary G` are disjoint. -/
theorem disjoint_graphCore_graphBoundary : Disjoint (graphCore G) (graphBoundary G) :=
  disjoint_sdiff_self_left

/-- The set $D(G) = \{v \in V \mid \forall w \in C(G),\; w \neq v \to v \sim w\}$ of
core-dominating vertices of $G$. -/
def coreDominatingSet : Set V := {v : V | ∀ w ∈ graphCore G, w ≠ v → G.Adj v w}

theorem coreDominatingSet_def :
    coreDominatingSet G = {v : V | ∀ w ∈ graphCore G, w ≠ v → G.Adj v w} := rfl

end BoundaryCoreDominatingExplicit

section BoundaryCoreDominating
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

@[simp, grind =] theorem mem_graphBoundary_iff {x : V} :
    x ∈ graphBoundary G ↔ ∃ y : V, G.edist x y = 3 := Iff.rfl

private lemma edist_eq_three_iff_dist_eq_three {x y : V} :
    G.edist x y = 3 ↔ G.dist x y = 3 := by
  rw [SimpleGraph.dist, ENat.toNat_eq_iff (by decide)]; rfl

/-- Membership in `graphBoundary G` in terms of `ℕ`-valued distance `G.dist`. -/
theorem mem_graphBoundary_iff_dist {x : V} : x ∈ graphBoundary G ↔ ∃ y : V, G.dist x y = 3 :=
  exists_congr fun _ ↦ edist_eq_three_iff_dist_eq_three

@[simp, grind =] theorem mem_graphCore_iff {x : V} : x ∈ graphCore G ↔ x ∉ graphBoundary G :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

variable (G) in
/-- `graphCore G` and `graphBoundary G` cover all vertices of `G`. -/
theorem graphCore_union_graphBoundary : graphCore G ∪ graphBoundary G = Set.univ := by
  ext x; by_cases hx : x ∈ graphBoundary G <;> simp [hx]

/-- In a graph with `G.ediam ≤ 3`, `x ∈ graphCore G` iff `∀ y, G.edist x y ≤ 2`. -/
theorem mem_graphCore_iff_edist_le_two (hG : G.ediam ≤ 3) {x : V} :
    x ∈ graphCore G ↔ ∀ y : V, G.edist x y ≤ 2 := by
  rw [mem_graphCore_iff, mem_graphBoundary_iff]
  push Not
  refine forall_congr' fun y ↦ ?_
  have hle : G.edist x y ≤ 3 := G.edist_le_ediam.trans hG
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle)
  rw [← hk] at hle ⊢
  have hk3 : k ≤ 3 := by exact_mod_cast hle
  refine ⟨fun hne ↦ ?_, fun hle2 heq ↦ ?_⟩
  · have hne' : k ≠ 3 := fun h ↦ hne (by rw [h]; rfl)
    exact_mod_cast (show k ≤ 2 by omega)
  · have hk2 : k ≤ 2 := by exact_mod_cast hle2
    have hk_eq : k = 3 := by exact_mod_cast heq
    omega

/-- In a graph with `G.ediam ≤ 3`, `x ∈ graphCore G` iff `∀ y, G.dist x y ≤ 2`. -/
theorem mem_graphCore_iff_dist_le_two (hG : G.ediam ≤ 3) {x : V} :
    x ∈ graphCore G ↔ ∀ y : V, G.dist x y ≤ 2 := by
  rw [mem_graphCore_iff_edist_le_two hG]
  refine forall_congr' fun y ↦ ?_
  have htop : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by decide) (G.edist_le_ediam.trans hG)
  rw [← ENat.natCast_toNat_eq_self.mpr htop]
  exact_mod_cast Iff.rfl

/-- If `G.ediam ≤ 2`, then `graphBoundary G` is empty. -/
theorem graphBoundary_eq_empty_of_ediam_le_two (hG : G.ediam ≤ 2) : graphBoundary G = ∅ := by
  ext x
  simp only [mem_graphBoundary_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro y hy
  have hle : G.edist x y ≤ 2 := G.edist_le_ediam.trans hG
  rw [hy] at hle; exact absurd hle (by decide)

/-- If `G.ediam ≤ 2`, then `graphCore G = Set.univ`. -/
theorem graphCore_eq_univ_of_ediam_le_two (hG : G.ediam ≤ 2) : graphCore G = Set.univ := by
  rw [graphCore_def, graphBoundary_eq_empty_of_ediam_le_two hG, Set.sdiff_empty]

@[simp, grind =] theorem mem_coreDominatingSet_iff {v : V} :
    v ∈ coreDominatingSet G ↔ ∀ w ∈ graphCore G, w ≠ v → G.Adj v w := Iff.rfl

/-- When `graphCore G = Set.univ`, `coreDominatingSet G` equals `G.universalVerts`. -/
theorem coreDominatingSet_eq_universalVerts_of_graphCore_eq_univ (h : graphCore G = Set.univ) :
    coreDominatingSet G = G.universalVerts := by
  ext v
  simp only [mem_coreDominatingSet_iff, h, Set.mem_univ, true_imp_iff]
  change (∀ w : V, w ≠ v → G.Adj v w) ↔ ∀ ⦃w : V⦄, v ≠ w → G.Adj v w
  exact ⟨fun hv _ hvw ↦ hv _ hvw.symm, fun hv _ hwv ↦ hv hwv.symm⟩

/-- In a graph `G` with `G.ediam ≤ 3` where every boundary vertex has a neighbor in `graphCore G`,
every core-dominating vertex belongs to `graphCore G`. -/
theorem coreDominatingSet_subset_graphCore_of_forall_boundary_adj (hG : G.ediam ≤ 3)
    (hb : ∀ z ∈ graphBoundary G, ∃ y ∈ graphCore G, G.Adj z y) :
    coreDominatingSet G ⊆ graphCore G := by
  intro v hv
  rw [mem_graphCore_iff_edist_le_two hG]
  intro z
  by_cases hz : z ∈ graphCore G
  · by_cases hzv : z = v
    · subst hzv; simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (hv z hz hzv)).le.trans (by decide)
  · rw [mem_graphCore_iff, Classical.not_not] at hz
    obtain ⟨y, hy, hzy⟩ := hb z hz
    by_cases hyv : y = v
    · subst hyv; exact (SimpleGraph.edist_eq_one_iff_adj.mpr hzy.symm).le.trans (by decide)
    · exact (SimpleGraph.Walk.cons (hv y hy hyv) (.cons hzy.symm .nil)).edist_le

/-- Graph isomorphisms preserve and reflect membership in `graphBoundary`. -/
theorem mem_graphBoundary_map_iff (e : G ≃g H) {x : V} :
    e x ∈ graphBoundary H ↔ x ∈ graphBoundary G := by
  rw [mem_graphBoundary_iff, mem_graphBoundary_iff, e.surjective.exists]
  exact exists_congr fun y ↦ by rw [e.edist_eq]

/-- A graph isomorphism `e : G ≃g H` maps `graphBoundary G` onto `graphBoundary H`. -/
theorem image_graphBoundary_of_iso (e : G ≃g H) : e '' graphBoundary G = graphBoundary H := by
  ext w; obtain ⟨x, rfl⟩ := e.surjective w
  rw [e.injective.mem_set_image, mem_graphBoundary_map_iff]

/-- Graph isomorphisms preserve and reflect membership in `graphCore`. -/
theorem mem_graphCore_map_iff (e : G ≃g H) {x : V} :
    e x ∈ graphCore H ↔ x ∈ graphCore G := by
  rw [mem_graphCore_iff, mem_graphCore_iff, mem_graphBoundary_map_iff]

/-- A graph isomorphism `e : G ≃g H` maps `graphCore G` onto `graphCore H`. -/
theorem image_graphCore_of_iso (e : G ≃g H) : e '' graphCore G = graphCore H := by
  ext w; obtain ⟨x, rfl⟩ := e.surjective w
  rw [e.injective.mem_set_image, mem_graphCore_map_iff]

/-- Graph isomorphisms preserve and reflect membership in `coreDominatingSet`. -/
theorem mem_coreDominatingSet_map_iff (e : G ≃g H) {v : V} :
    e v ∈ coreDominatingSet H ↔ v ∈ coreDominatingSet G := by
  rw [mem_coreDominatingSet_iff, mem_coreDominatingSet_iff, e.surjective.forall]
  exact forall_congr' fun _ ↦ by rw [mem_graphCore_map_iff, e.injective.ne_iff, e.map_adj_iff]

/-- A graph isomorphism `e : G ≃g H` maps `coreDominatingSet G` onto `coreDominatingSet H`. -/
theorem image_coreDominatingSet_of_iso (e : G ≃g H) :
    e '' coreDominatingSet G = coreDominatingSet H := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w
  rw [e.injective.mem_set_image, mem_coreDominatingSet_map_iff]

/-- Equivalence `coreDominatingSet G ≃ coreDominatingSet H` induced by `e : G ≃g H`. -/
def coreDominatingSetEquivOfIso (e : G ≃g H) : coreDominatingSet G ≃ coreDominatingSet H where
  toFun v := ⟨e v.1, (mem_coreDominatingSet_map_iff e).mpr v.2⟩
  invFun w := ⟨e.symm w.1, (mem_coreDominatingSet_map_iff e.symm).mpr w.2⟩
  left_inv v := by exact Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := by exact Subtype.ext (e.apply_symm_apply w.1)

theorem coreDominatingSetEquivOfIso_def (e : G ≃g H) (v : coreDominatingSet G) :
    coreDominatingSetEquivOfIso e v = ⟨e v.1, (mem_coreDominatingSet_map_iff e).mpr v.2⟩ := rfl

@[simp, grind =] theorem coreDominatingSetEquivOfIso_apply (e : G ≃g H)
    (v : coreDominatingSet G) : (coreDominatingSetEquivOfIso e v : W) = e v.1 := rfl

@[simp, grind =] theorem coreDominatingSetEquivOfIso_symm_apply (e : G ≃g H)
    (w : coreDominatingSet H) : ((coreDominatingSetEquivOfIso e).symm w : V) = e.symm w.1 := rfl

/-- Isomorphic graphs have equal `ENat.card` of core-dominating vertices. -/
theorem enatCard_coreDominatingSet_eq_of_iso (e : G ≃g H) :
    ENat.card (coreDominatingSet G) = ENat.card (coreDominatingSet H) :=
  ENat.card_congr (coreDominatingSetEquivOfIso e)

/-- Isomorphic graphs have equal `Set.ncard` of core-dominating vertices. -/
theorem ncard_coreDominatingSet_eq_of_iso (e : G ≃g H) :
    (coreDominatingSet G).ncard = (coreDominatingSet H).ncard :=
  Set.ncard_congr' (coreDominatingSetEquivOfIso e)

end BoundaryCoreDominating

/-- Isomorphic graphs in the same universe have equal `Cardinal.mk` of core-dominating vertices. -/
theorem cardinalMk_coreDominatingSet_eq_of_iso.{u} {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    Cardinal.mk (coreDominatingSet G) = Cardinal.mk (coreDominatingSet H) :=
  Cardinal.mk_congr (coreDominatingSetEquivOfIso e)

/-! ### 7. Distance-Three Equivalence, Core Transfer, and Singleton-Class Criterion -/

section CoreTransferAndSingletonCriterion
variable {R : Type*} [CommSemiring R]

private lemma compressedZeroDivisorGraph_edist_eq_three_of_zeroDivisorGraph
    {x y : Ring.nonZeroZeroDivisors R}
    (hd : (SimpleGraph.zeroDivisorGraph R).edist x y = 3) :
    (compressedZeroDivisorGraph R).edist (toCompressedVertex R x) (toCompressedVertex R y) = 3 := by
  have hne : x ≠ y := fun h ↦ by subst h; simp at hd
  have hmul_ne : x.1 * y.1 ≠ 0 := fun hmul ↦ by
    have hadj : (SimpleGraph.zeroDivisorGraph R).Adj x y := ⟨hne, hmul⟩
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at hd
    exact absurd hd (by decide)
  have hle : (compressedZeroDivisorGraph R).edist
      (toCompressedVertex R x) (toCompressedVertex R y) ≤ 3 :=
    compressedZeroDivisorGraph_edist_le_three R _ _
  have hne0 : (compressedZeroDivisorGraph R).edist
      (toCompressedVertex R x) (toCompressedVertex R y) ≠ 0 := by
    rw [ne_eq, SimpleGraph.edist_eq_zero_iff, toCompressedVertex_eq_iff]
    intro hann
    obtain ⟨z, hz0, hxz⟩ := x.2.2
    have hyz : y.1 * z = 0 := by
      rwa [← mem_elemAnnihilator_iff, ← hann, mem_elemAnnihilator_iff]
    let z' : Ring.nonZeroZeroDivisors R := ⟨z, hz0, x.1, x.2.1, mul_comm z x.1 ▸ hxz⟩
    by_cases hzx : z' = x
    · exact hmul_ne (mul_comm y.1 x.1 ▸ congrArg Subtype.val hzx ▸ hyz)
    · by_cases hzy : z' = y
      · exact hmul_ne (congrArg Subtype.val hzy ▸ hxz)
      · have h1 : (SimpleGraph.zeroDivisorGraph R).Adj x z' := ⟨Ne.symm hzx, hxz⟩
        have h2 : (SimpleGraph.zeroDivisorGraph R).Adj z' y := ⟨hzy, mul_comm y.1 z ▸ hyz⟩
        have hw : (SimpleGraph.zeroDivisorGraph R).edist x y ≤ 2 :=
          (SimpleGraph.Walk.cons h1 (.cons h2 .nil)).edist_le
        rw [hd] at hw; exact absurd hw (by decide)
  have hne1 : (compressedZeroDivisorGraph R).edist
      (toCompressedVertex R x) (toCompressedVertex R y) ≠ 1 := by
    rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj, compressedZeroDivisorGraph_adj_mk]
    exact fun ⟨_, hmul⟩ ↦ hmul_ne hmul
  have hne2 : (compressedZeroDivisorGraph R).edist
      (toCompressedVertex R x) (toCompressedVertex R y) ≠ 2 := by
    rw [ne_eq, SimpleGraph.edist_eq_two_iff]
    rintro ⟨-, -, w, hw⟩
    induction w using CompressedVertex.ind with | mk z =>
    rw [SimpleGraph.mem_commonNeighbors, compressedZeroDivisorGraph_adj_mk_iff_ne,
      compressedZeroDivisorGraph_adj_mk_iff_ne] at hw
    obtain ⟨⟨hxz_ne, hxz⟩, ⟨hyz_ne, hyz⟩⟩ := hw
    have h1 : (SimpleGraph.zeroDivisorGraph R).Adj x z := ⟨fun h ↦ hxz_ne (congrArg _ h), hxz⟩
    have h2 : (SimpleGraph.zeroDivisorGraph R).Adj z y :=
      ⟨fun h ↦ hyz_ne (congrArg _ h.symm), mul_comm y.1 z.1 ▸ hyz⟩
    have hw2 : (SimpleGraph.zeroDivisorGraph R).edist x y ≤ 2 :=
      (SimpleGraph.Walk.cons h1 (.cons h2 .nil)).edist_le
    rw [hd] at hw2; exact absurd hw2 (by decide)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle)
  rw [← hk] at hle hne0 hne1 hne2 ⊢
  have hk3 : k ≤ 3 := by exact_mod_cast hle
  have hk0 : k ≠ 0 := fun h ↦ hne0 (by rw [h]; rfl)
  have hk1 : k ≠ 1 := fun h ↦ hne1 (by rw [h]; rfl)
  have hk2 : k ≠ 2 := fun h ↦ hne2 (by rw [h]; rfl)
  exact_mod_cast (show k = 3 by omega)

/-- Extended distance `3` in `compressedZeroDivisorGraph R` is equivalent to extended distance `3`
in `SimpleGraph.zeroDivisorGraph R`. -/
theorem compressedZeroDivisorGraph_edist_eq_three_iff {x y : Ring.nonZeroZeroDivisors R} :
    (compressedZeroDivisorGraph R).edist (toCompressedVertex R x) (toCompressedVertex R y) = 3 ↔
      (SimpleGraph.zeroDivisorGraph R).edist x y = 3 :=
  ⟨fun h ↦ le_antisymm (SimpleGraph.zeroDivisorGraph_edist_le_three R x y)
    (h ▸ compressedZeroDivisorGraph_edist_le_edist x y),
    compressedZeroDivisorGraph_edist_eq_three_of_zeroDivisorGraph⟩

/-- Extended distance `3` in `associateClassGraph R` is equivalent to extended distance `3` in
`SimpleGraph.zeroDivisorGraph R`. -/
theorem associateClassGraph_edist_eq_three_iff {x y : Ring.nonZeroZeroDivisors R} :
    (associateClassGraph R).edist (toAssociateVertex R x) (toAssociateVertex R y) = 3 ↔
      (SimpleGraph.zeroDivisorGraph R).edist x y = 3 := by
  refine ⟨fun h ↦ le_antisymm (SimpleGraph.zeroDivisorGraph_edist_le_three R x y)
    (h ▸ associateClassGraph_edist_le_edist x y), fun h ↦ ?_⟩
  have hE := compressedZeroDivisorGraph_edist_eq_three_of_zeroDivisorGraph h
  refine le_antisymm (associateClassGraph_edist_le_three R _ _) ?_
  calc (3 : ℕ∞) = (compressedZeroDivisorGraph R).edist
        (associateToCompressed R (toAssociateVertex R x))
        (associateToCompressed R (toAssociateVertex R y)) := hE.symm
    _ ≤ (associateClassGraph R).edist (toAssociateVertex R x) (toAssociateVertex R y) :=
        compressedZeroDivisorGraph_edist_le_associateClassGraph_edist _ _

/-- Equivalence (`List.TFAE`) of extended distance `3` across `SimpleGraph.zeroDivisorGraph R`,
`associateClassGraph R`, and `compressedZeroDivisorGraph R`. -/
theorem edist_eq_three_tfae (x y : Ring.nonZeroZeroDivisors R) :
    List.TFAE
      [ (SimpleGraph.zeroDivisorGraph R).edist x y = 3,
        (associateClassGraph R).edist (toAssociateVertex R x) (toAssociateVertex R y) = 3,
        (compressedZeroDivisorGraph R).edist
          (toCompressedVertex R x) (toCompressedVertex R y) = 3 ] := by
  tfae_have 1 ↔ 2 := associateClassGraph_edist_eq_three_iff.symm
  tfae_have 1 ↔ 3 := compressedZeroDivisorGraph_edist_eq_three_iff.symm
  tfae_finish

/-- Distance `3` in `associateClassGraph R` is equivalent to distance `3` in
`SimpleGraph.zeroDivisorGraph R`. -/
theorem associateClassGraph_dist_eq_three_iff {x y : Ring.nonZeroZeroDivisors R} :
    (associateClassGraph R).dist (toAssociateVertex R x) (toAssociateVertex R y) = 3 ↔
      (SimpleGraph.zeroDivisorGraph R).dist x y = 3 := by
  rw [← edist_eq_three_iff_dist_eq_three, ← edist_eq_three_iff_dist_eq_three,
    associateClassGraph_edist_eq_three_iff]

/-- Distance `3` in `compressedZeroDivisorGraph R` is equivalent to distance `3` in
`SimpleGraph.zeroDivisorGraph R`. -/
theorem compressedZeroDivisorGraph_dist_eq_three_iff {x y : Ring.nonZeroZeroDivisors R} :
    (compressedZeroDivisorGraph R).dist (toCompressedVertex R x) (toCompressedVertex R y) = 3 ↔
      (SimpleGraph.zeroDivisorGraph R).dist x y = 3 := by
  rw [← edist_eq_three_iff_dist_eq_three, ← edist_eq_three_iff_dist_eq_three,
    compressedZeroDivisorGraph_edist_eq_three_iff]

/-- Equivalence (`List.TFAE`) of `ℕ`-valued distance `3` across `SimpleGraph.zeroDivisorGraph R`,
`associateClassGraph R`, and `compressedZeroDivisorGraph R`. -/
theorem dist_eq_three_tfae (x y : Ring.nonZeroZeroDivisors R) :
    List.TFAE
      [ (SimpleGraph.zeroDivisorGraph R).dist x y = 3,
        (associateClassGraph R).dist (toAssociateVertex R x) (toAssociateVertex R y) = 3,
        (compressedZeroDivisorGraph R).dist
          (toCompressedVertex R x) (toCompressedVertex R y) = 3 ] := by
  tfae_have 1 ↔ 2 := associateClassGraph_dist_eq_three_iff.symm
  tfae_have 1 ↔ 3 := compressedZeroDivisorGraph_dist_eq_three_iff.symm
  tfae_finish

/-- `toAssociateVertex R x` lies in `graphBoundary (associateClassGraph R)` iff `x` lies in
`graphBoundary (SimpleGraph.zeroDivisorGraph R)`. -/
theorem toAssociateVertex_mem_graphBoundary_iff {x : Ring.nonZeroZeroDivisors R} :
    toAssociateVertex R x ∈ graphBoundary (associateClassGraph R) ↔
      x ∈ graphBoundary (SimpleGraph.zeroDivisorGraph R) := by
  rw [mem_graphBoundary_iff, mem_graphBoundary_iff, (toAssociateVertex_surjective R).exists]
  exact exists_congr fun _ ↦ associateClassGraph_edist_eq_three_iff

/-- `toCompressedVertex R x` lies in `graphBoundary (compressedZeroDivisorGraph R)` iff `x` lies in
`graphBoundary (SimpleGraph.zeroDivisorGraph R)`. -/
theorem toCompressedVertex_mem_graphBoundary_iff {x : Ring.nonZeroZeroDivisors R} :
    toCompressedVertex R x ∈ graphBoundary (compressedZeroDivisorGraph R) ↔
      x ∈ graphBoundary (SimpleGraph.zeroDivisorGraph R) := by
  rw [mem_graphBoundary_iff, mem_graphBoundary_iff, (toCompressedVertex_surjective R).exists]
  exact exists_congr fun _ ↦ compressedZeroDivisorGraph_edist_eq_three_iff

/-- Equivalence (`List.TFAE`) of boundary membership across `SimpleGraph.zeroDivisorGraph R`,
`associateClassGraph R`, and `compressedZeroDivisorGraph R`. -/
theorem mem_graphBoundary_tfae (x : Ring.nonZeroZeroDivisors R) :
    List.TFAE
      [ x ∈ graphBoundary (SimpleGraph.zeroDivisorGraph R),
        toAssociateVertex R x ∈ graphBoundary (associateClassGraph R),
        toCompressedVertex R x ∈ graphBoundary (compressedZeroDivisorGraph R) ] := by
  tfae_have 1 ↔ 2 := toAssociateVertex_mem_graphBoundary_iff.symm
  tfae_have 1 ↔ 3 := toCompressedVertex_mem_graphBoundary_iff.symm
  tfae_finish

/-- `toAssociateVertex R x` lies in `graphCore (associateClassGraph R)` iff `x` lies in
`graphCore (SimpleGraph.zeroDivisorGraph R)`. -/
theorem toAssociateVertex_mem_graphCore_iff {x : Ring.nonZeroZeroDivisors R} :
    toAssociateVertex R x ∈ graphCore (associateClassGraph R) ↔
      x ∈ graphCore (SimpleGraph.zeroDivisorGraph R) := by
  rw [mem_graphCore_iff, mem_graphCore_iff, toAssociateVertex_mem_graphBoundary_iff]

/-- `toCompressedVertex R x` lies in `graphCore (compressedZeroDivisorGraph R)` iff `x` lies in
`graphCore (SimpleGraph.zeroDivisorGraph R)`. -/
theorem toCompressedVertex_mem_graphCore_iff {x : Ring.nonZeroZeroDivisors R} :
    toCompressedVertex R x ∈ graphCore (compressedZeroDivisorGraph R) ↔
      x ∈ graphCore (SimpleGraph.zeroDivisorGraph R) := by
  rw [mem_graphCore_iff, mem_graphCore_iff, toCompressedVertex_mem_graphBoundary_iff]

/-- Equivalence (`List.TFAE`) of core membership across `SimpleGraph.zeroDivisorGraph R`,
`associateClassGraph R`, and `compressedZeroDivisorGraph R`. -/
theorem mem_graphCore_tfae (x : Ring.nonZeroZeroDivisors R) :
    List.TFAE
      [ x ∈ graphCore (SimpleGraph.zeroDivisorGraph R),
        toAssociateVertex R x ∈ graphCore (associateClassGraph R),
        toCompressedVertex R x ∈ graphCore (compressedZeroDivisorGraph R) ] := by
  tfae_have 1 ↔ 2 := toAssociateVertex_mem_graphCore_iff.symm
  tfae_have 1 ↔ 3 := toCompressedVertex_mem_graphCore_iff.symm
  tfae_finish

variable (R) in
/-- The core of `compressedZeroDivisorGraph R` is the image of `graphCore (zeroDivisorGraph R)`
under `toCompressedVertex R`. -/
theorem graphCore_compressedZeroDivisorGraph_eq_image :
    graphCore (compressedZeroDivisorGraph R) =
      toCompressedVertex R '' graphCore (SimpleGraph.zeroDivisorGraph R) := by
  ext u
  induction u using CompressedVertex.ind with | mk x =>
  refine ⟨fun hx ↦ ⟨x, toCompressedVertex_mem_graphCore_iff.mp hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, heq⟩; rw [← heq]; exact toCompressedVertex_mem_graphCore_iff.mpr hy

variable (R) in
/-- The core of `associateClassGraph R` is the image of `graphCore (zeroDivisorGraph R)` under
`toAssociateVertex R`. -/
theorem graphCore_associateClassGraph_eq_image :
    graphCore (associateClassGraph R) =
      toAssociateVertex R '' graphCore (SimpleGraph.zeroDivisorGraph R) := by
  ext u
  induction u using AssociateVertex.ind with | mk x =>
  refine ⟨fun hx ↦ ⟨x, toAssociateVertex_mem_graphCore_iff.mp hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, heq⟩; rw [← heq]; exact toAssociateVertex_mem_graphCore_iff.mpr hy

/-- `toCompressedVertex R` is a graph isomorphism from `SimpleGraph.zeroDivisorGraph R` to
`compressedZeroDivisorGraph R` iff every annihilator class of a nonzero zero divisor is a
subsingleton. -/
theorem isGraphIso_toCompressedVertex_iff_subsingleton :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
        (toCompressedVertex R) ↔
      ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton := by
  rw [isGraphIso_toCompressedVertex_iff_injective]
  refine ⟨fun hinj a x hx y hy ↦ ?_, fun hsub x y hxy ↦ ?_⟩
  · have hx_zds : x ∈ Ring.nonZeroZeroDivisors R :=
      annihilatorClass_subset_nonZeroZeroDivisors a.2 hx
    have hy_zds : y ∈ Ring.nonZeroZeroDivisors R :=
      annihilatorClass_subset_nonZeroZeroDivisors a.2 hy
    have heq : toCompressedVertex R ⟨x, hx_zds⟩ = toCompressedVertex R ⟨y, hy_zds⟩ :=
      toCompressedVertex_eq_iff.mpr (hx.trans hy.symm)
    exact congrArg Subtype.val (hinj heq)
  · rw [toCompressedVertex_eq_iff] at hxy
    exact Subtype.ext (hsub y hxy (self_mem_annihilatorClass R y.1))

/-- `toCompressedVertex R` is a graph isomorphism from `SimpleGraph.zeroDivisorGraph R` to
`compressedZeroDivisorGraph R` iff every annihilator class of a nonzero zero divisor has
`Set.ncard = 1`. -/
theorem isGraphIso_toCompressedVertex_iff_ncard_eq_one :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
        (toCompressedVertex R) ↔
      ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).ncard = 1 := by
  rw [isGraphIso_toCompressedVertex_iff_subsingleton]
  exact forall_congr' fun _ ↦ annihilatorClass_ncard_eq_one_iff.symm

end CoreTransferAndSingletonCriterion

end Papers.arxiv_2609_36021
