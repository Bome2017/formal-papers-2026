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

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2609_19882.FactorExtensions
public import Papers.arxiv_2609_19882.GroupRings

import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Quasinilpotents, Generalized Quasi $t$-Fine Rings, and Group-Ring Criteria

Formalization of quasinilpotent elements, quasi-fine and quasi-$t$-fine element decompositions,
generalized quasi $t$-fine and quasi $t$-fine rings, separating commutative local examples in
positive and zero characteristic, locality of the center, nil-ideal lifting in positive
characteristic, group-ring criteria, and concluding open problems from Section 3 of Mai Hoang Bien,
Peter Vassilev Danchev, and Mojtaba Ramezan-Nassab, *Generalized $t$-Fine and Quasi $t$-Fine Rings*
(`arXiv:2609.19882`), proved under standard Lean axioms.

## Main declarations

* Quasinilpotents and element decompositions: `quasinilpotentSet`, `mem_quasinilpotentSet_iff`,
  `nilpotent_mem_quasinilpotentSet`, `jacobson_subset_quasinilpotentSet`,
  `nilpotentSet_union_jacobson_subset_quasinilpotentSet`, `quasinilpotentSet_eq_jacobson`,
  `conj_mem_quasinilpotentSet`, `IsQuasiFineElement`, `IsQuasiTFineElement`,
  `notMem_jacobson_of_isQuasiFineElement`, `notMem_jacobson_of_isQuasiTFineElement`,
  `IsQuasiFineElement.conj`, and `IsQuasiTFineElement.conj`.
* Ring classes and hierarchy: `IsGeneralizedQuasiTFineRing`, `IsQuasiTFineRing`,
  `IsGeneralizedTFineRing.toIsGeneralizedQuasiTFineRing`, `IsTFineRing.toIsQuasiTFineRing`,
  `jacobson_eq_bot_of_isQuasiTFineRing`, `IsQuasiTFineRing.toIsGeneralizedQuasiTFineRing`, and
  `isQuasiTFineRing_iff_isGeneralizedQuasiTFineRing_and_jacobson_eq_bot`.
* Separating examples: `isGeneralizedQuasiTFineRing_powerSeries_and_not_isGeneralizedTFineRing` on
  `PowerSeries F` over finite fields $F$, and
  `isGeneralizedQuasiTFineRing_localization_two_and_not_isGeneralizedTFineRing` on
  `Localization.AtPrime (Ideal.span {(2 : ℤ)})`.
* Center locality, nil-ideal lifting, and group rings:
  `isLocalRing_center_of_isGeneralizedQuasiTFineRing`,
  `isGeneralizedQuasiTFineRing_of_surjective_of_ker_nil`,
  `isGeneralizedQuasiTFineRing_of_quotient_of_forall_isNilpotent`,
  `isGeneralizedQuasiTFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup`,
  `isGeneralizedQuasiTFineRing_and_exists_prime_isPGroup_of_monoidAlgebra`,
  `isGeneralizedQuasiTFineRing_monoidAlgebra_field_iff`,
  `isLocalRing_monoidAlgebra_of_isGeneralizedQuasiTFineRing`, and
  `isGeneralizedQuasiTFineRing_monoidAlgebra_powerSeries_zmod_two_dihedral_four`.
* Open problems: `ExistsNonFineQuasiTFineRing`,
  `ExistsNonGeneralizedFineGeneralizedQuasiTFineRing`, and
  `ExistsNonFineQuasiTFineRing.existsNonGeneralizedFineGeneralizedQuasiTFineRing`.

## Source correspondence

In `Generalized_t-Fine_Rings__final.tex`: Section 3, covering lines 840–880 (quasinilpotent set
$\mathcal{Q}(R)$, Definition 3.1,
Example 3.2 `\label{ex 31}`, Example 3.3 `\label{ex 32}`, and $\mathcal{Q}(R) = \mathrm{J}(R)$ for
commutative rings) and lines 1050–1121 (Lemma 3.7 `\label{center2}`, unit conjugation on line 1058,
Lemma 3.9 `\label{factor2}`, Proposition 3.10 `\label{group ring3}`, Corollary 3.11, quasi
$t$-fine rings on lines 1115–1117, and Problem 3.12 on lines 1119–1121; the column-finite subring
Example 3.4 on lines 881–967 and matrix results Lemmas 3.5–3.6 and Proposition 3.8 on lines
970–1063 are formalized in sibling modules).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19882

universe u

/-! ### Quasinilpotents and quasi-fine / quasi-$t$-fine elements -/

section QuasinilpotentsAndElements

/-- The subset $\mathcal{Q}(R)$ of *quasinilpotent elements* of an associative unital ring $R$,
consisting of those $q \in R$ such that $1 - x q \in R^\times$ for every $x \in R$ commuting with
$q$. -/
def quasinilpotentSet (R : Type*) [Ring R] : Set R :=
  {q : R | ∀ x : R, Commute x q → IsUnit (1 - x * q)}

/-- Explicit set-builder definition of `quasinilpotentSet`. -/
theorem quasinilpotentSet_def (R : Type*) [Ring R] :
    quasinilpotentSet R = {q : R | ∀ x : R, Commute x q → IsUnit (1 - x * q)} := by rfl

/-- Zero belongs to `quasinilpotentSet R`. -/
theorem zero_mem_quasinilpotentSet (R : Type*) [Ring R] : (0 : R) ∈ quasinilpotentSet R :=
  fun _ _ ↦ by simp

/-- An element $x$ of a ring $R$ is a *quasi-fine element* if $x = u + q$ with $u \in R^\times$ and
$q \in \mathcal{Q}(R)$. -/
def IsQuasiFineElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∃ u : Rˣ, ∃ q ∈ quasinilpotentSet R, (u : R) + q = x

/-- An element $x$ of a ring $R$ is a *quasi-$t$-fine element* if $x = u + q$ for some torsion unit
$u \in \mathcal{T}(R)$ and quasinilpotent element $q \in \mathcal{Q}(R)$. -/
def IsQuasiTFineElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∃ u : Rˣ, IsOfFinOrder u ∧ ∃ q ∈ quasinilpotentSet R, (u : R) + q = x

/-- Every quasi-$t$-fine element is a quasi-fine element. -/
theorem IsQuasiTFineElement.isQuasiFineElement {R : Type*} [Ring R] {x : R}
    (hx : IsQuasiTFineElement x) : IsQuasiFineElement x := by
  obtain ⟨u, _, q, hq, h⟩ := hx
  exact ⟨u, q, hq, h⟩

/-- In any ring $R$, $1$ is a quasi-$t$-fine element ($1 = 1 + 0$). -/
theorem isQuasiTFineElement_one (R : Type*) [Ring R] : IsQuasiTFineElement (1 : R) :=
  ⟨1, IsOfFinOrder.one, 0, zero_mem_quasinilpotentSet R, add_zero 1⟩

/-- In any ring $R$, $1$ is a quasi-fine element ($1 = 1 + 0$). -/
theorem isQuasiFineElement_one (R : Type*) [Ring R] : IsQuasiFineElement (1 : R) :=
  (isQuasiTFineElement_one R).isQuasiFineElement

variable {R S : Type*} [Ring R] [Ring S]

/-- Membership in `quasinilpotentSet R` unfolds to invertibility of $1 - x q$ for all $x$ commuting
with $q$. -/
@[simp, grind =] theorem mem_quasinilpotentSet_iff {q : R} :
    q ∈ quasinilpotentSet R ↔ ∀ x : R, Commute x q → IsUnit (1 - x * q) := by rfl

private lemma neg_mem_quasinilpotentSet_of_mem {q : R} (hq : q ∈ quasinilpotentSet R) :
    -q ∈ quasinilpotentSet R := by
  intro x hx
  have hx' : Commute (-x) q := by
    change (-x) * q = q * (-x)
    rw [neg_mul, ← mul_neg, hx.eq, neg_mul, ← mul_neg]
  simpa [mul_neg, neg_mul] using hq (-x) hx'

/-- Negation preserves and reflects membership in `quasinilpotentSet R`. -/
theorem neg_mem_quasinilpotentSet_iff {q : R} :
    -q ∈ quasinilpotentSet R ↔ q ∈ quasinilpotentSet R :=
  ⟨fun h ↦ neg_neg q ▸ neg_mem_quasinilpotentSet_of_mem h, neg_mem_quasinilpotentSet_of_mem⟩

/-- Every nilpotent element of $R$ is quasinilpotent: $\mathrm{Nil}(R) \subseteq \mathcal{Q}(R)$. -/
theorem nilpotent_mem_quasinilpotentSet {q : R} (hq : IsNilpotent q) :
    q ∈ quasinilpotentSet R :=
  fun _ hxq ↦ by simpa [sub_eq_add_neg] using (hxq.isNilpotent_mul_left hq).neg.isUnit_one_add

/-- The Jacobson radical is contained in the set of quasinilpotent elements:
$\mathrm{J}(R) \subseteq \mathcal{Q}(R)$. -/
theorem jacobson_subset_quasinilpotentSet :
    (Ring.jacobson R : Set R) ⊆ quasinilpotentSet R :=
  fun _ hq x _ ↦ by
    simpa [sub_eq_add_neg, neg_mul] using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hq (-x)

/-- Both nilpotent elements and Jacobson-radical elements are quasinilpotent:
$\mathrm{Nil}(R) \cup \mathrm{J}(R) \subseteq \mathcal{Q}(R)$. -/
theorem nilpotentSet_union_jacobson_subset_quasinilpotentSet :
    nilpotentSet R ∪ (Ring.jacobson R : Set R) ⊆ quasinilpotentSet R :=
  Set.union_subset (fun _ h ↦ nilpotent_mem_quasinilpotentSet (mem_nilpotentSet_iff.mp h))
    jacobson_subset_quasinilpotentSet

/-- In any commutative ring $C$, the quasinilpotent set coincides with the Jacobson radical:
$\mathcal{Q}(C) = \mathrm{J}(C)$. -/
theorem quasinilpotentSet_eq_jacobson {C : Type*} [CommRing C] :
    quasinilpotentSet C = (Ring.jacobson C : Set C) := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) jacobson_subset_quasinilpotentSet
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
  simpa [sub_eq_add_neg, neg_mul] using hq (-y) (Commute.all (-y) q)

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

private lemma mem_quasinilpotentSet_of_ringEquiv (e : R ≃+* S) {q : R}
    (hq : q ∈ quasinilpotentSet R) : e q ∈ quasinilpotentSet S := by
  intro y hy
  have hx : Commute (e.symm y) q := by simpa using hy.map (e.symm : S →+* R)
  simpa [map_sub, map_one, map_mul] using (hq (e.symm y) hx).map (e : R →+* S)

/-- Ring equivalences preserve and reflect membership in `quasinilpotentSet`. -/
theorem RingEquiv.mem_quasinilpotentSet_iff (e : R ≃+* S) {q : R} :
    e q ∈ quasinilpotentSet S ↔ q ∈ quasinilpotentSet R :=
  ⟨fun h ↦ by simpa using mem_quasinilpotentSet_of_ringEquiv e.symm h,
   mem_quasinilpotentSet_of_ringEquiv e⟩

/-- Conjugation $q \mapsto w q w^{-1}$ by any unit $w \in R^\times$ preserves quasinilpotency. -/
theorem conj_mem_quasinilpotentSet (w : Rˣ) {q : R} (hq : q ∈ quasinilpotentSet R) :
    (w : R) * q * ((w⁻¹ : Rˣ) : R) ∈ quasinilpotentSet R :=
  (RingEquiv.mem_quasinilpotentSet_iff (conjRingEquiv w)).mpr hq

/-- Explicit definition of `IsQuasiFineElement`. -/
theorem isQuasiFineElement_def (x : R) :
    IsQuasiFineElement x = (∃ u : Rˣ, ∃ q ∈ quasinilpotentSet R, (u : R) + q = x) := by rfl

/-- Defining equivalence for `IsQuasiFineElement`. -/
@[simp, grind =] theorem isQuasiFineElement_iff {x : R} :
    IsQuasiFineElement x ↔ ∃ u : Rˣ, ∃ q ∈ quasinilpotentSet R, (u : R) + q = x := by rfl

/-- Explicit definition of `IsQuasiTFineElement`. -/
theorem isQuasiTFineElement_def (x : R) :
    IsQuasiTFineElement x =
      (∃ u : Rˣ, IsOfFinOrder u ∧ ∃ q ∈ quasinilpotentSet R, (u : R) + q = x) := by rfl

/-- Defining equivalence for `IsQuasiTFineElement`. -/
@[simp, grind =] theorem isQuasiTFineElement_iff {x : R} :
    IsQuasiTFineElement x ↔
      ∃ u : Rˣ, IsOfFinOrder u ∧ ∃ q ∈ quasinilpotentSet R, (u : R) + q = x := by rfl

/-- Equivalence between `IsQuasiTFineElement x` and decomposition over `torsionUnitSet` and
`quasinilpotentSet`. -/
theorem isQuasiTFineElement_iff_exists_mem {x : R} :
    IsQuasiTFineElement x ↔ ∃ u ∈ torsionUnitSet R, ∃ q ∈ quasinilpotentSet R, u + q = x := by
  refine ⟨fun ⟨u, hu, q, hq, h⟩ ↦ ⟨(u : R), mem_torsionUnitSet_iff.mpr ⟨u, hu, rfl⟩, q, hq, h⟩, ?_⟩
  rintro ⟨_, hu, q, hq, h⟩
  obtain ⟨u, hu_fin, rfl⟩ := mem_torsionUnitSet_iff.mp hu
  exact ⟨u, hu_fin, q, hq, h⟩

/-- Every fine element is a quasi-fine element. -/
theorem IsFineElement.isQuasiFineElement {x : R} (hx : IsFineElement x) : IsQuasiFineElement x := by
  obtain ⟨u, q, hq, h⟩ := isFineElement_iff.mp hx
  exact ⟨u, q, nilpotent_mem_quasinilpotentSet hq, h⟩

/-- Every $t$-fine element is a quasi-$t$-fine element. -/
theorem IsTFineElement.isQuasiTFineElement {x : R} (hx : IsTFineElement x) :
    IsQuasiTFineElement x := by
  obtain ⟨u, hu, q, hq, h⟩ := isTFineElement_iff.mp hx
  exact ⟨u, hu, q, nilpotent_mem_quasinilpotentSet hq, h⟩

private lemma isQuasiFineElement_of_ringEquiv (e : R ≃+* S) {x : R} (hx : IsQuasiFineElement x) :
    IsQuasiFineElement (e x) := by
  obtain ⟨u, q, hq, rfl⟩ := hx
  exact ⟨Units.map (e : R →+* S).toMonoidHom u, e q,
    (RingEquiv.mem_quasinilpotentSet_iff e).mpr hq, by simp⟩

private lemma isQuasiTFineElement_of_ringEquiv (e : R ≃+* S) {x : R} (hx : IsQuasiTFineElement x) :
    IsQuasiTFineElement (e x) := by
  obtain ⟨u, hu, q, hq, rfl⟩ := hx
  exact ⟨Units.map (e : R →+* S).toMonoidHom u,
    (Units.map (e : R →+* S).toMonoidHom).isOfFinOrder hu, e q,
    (RingEquiv.mem_quasinilpotentSet_iff e).mpr hq, by simp⟩

/-- Ring equivalences preserve and reflect `IsQuasiFineElement`. -/
theorem RingEquiv.isQuasiFineElement_iff (e : R ≃+* S) {x : R} :
    IsQuasiFineElement (e x) ↔ IsQuasiFineElement x :=
  ⟨fun h ↦ by simpa using isQuasiFineElement_of_ringEquiv e.symm h,
   isQuasiFineElement_of_ringEquiv e⟩

/-- Ring equivalences preserve and reflect `IsQuasiTFineElement`. -/
theorem RingEquiv.isQuasiTFineElement_iff (e : R ≃+* S) {x : R} :
    IsQuasiTFineElement (e x) ↔ IsQuasiTFineElement x :=
  ⟨fun h ↦ by simpa using isQuasiTFineElement_of_ringEquiv e.symm h,
   isQuasiTFineElement_of_ringEquiv e⟩

/-- Conjugation $x \mapsto w x w^{-1}$ by any unit $w \in R^\times$ preserves quasi-fine
elements. -/
theorem IsQuasiFineElement.conj (w : Rˣ) {x : R} (hx : IsQuasiFineElement x) :
    IsQuasiFineElement ((w : R) * x * ((w⁻¹ : Rˣ) : R)) :=
  (RingEquiv.isQuasiFineElement_iff (conjRingEquiv w)).mpr hx

/-- Conjugation $x \mapsto w x w^{-1}$ by any unit $w \in R^\times$ preserves quasi-$t$-fine
elements. -/
theorem IsQuasiTFineElement.conj (w : Rˣ) {x : R} (hx : IsQuasiTFineElement x) :
    IsQuasiTFineElement ((w : R) * x * ((w⁻¹ : Rˣ) : R)) :=
  (RingEquiv.isQuasiTFineElement_iff (conjRingEquiv w)).mpr hx

/-- In any nontrivial ring $R$, no sum of a unit and a quasinilpotent element belongs to
$\mathrm{J}(R)$: $\mathcal{U}(R) + \mathcal{Q}(R) \subseteq R \setminus \mathrm{J}(R)$. -/
theorem notMem_jacobson_of_isQuasiFineElement [Nontrivial R] {x : R} (hx : IsQuasiFineElement x) :
    x ∉ Ring.jacobson R := by
  obtain ⟨u, q, hq, rfl⟩ := hx
  intro hxJ
  have hu1 : IsUnit (1 + (-((u⁻¹ : Rˣ) : R)) * ((u : R) + q)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxJ (-((u⁻¹ : Rˣ) : R))
  rw [show 1 + (-((u⁻¹ : Rˣ) : R)) * ((u : R) + q) = -(((u⁻¹ : Rˣ) : R) * q) by
    rw [neg_mul, mul_add, Units.inv_mul]; abel] at hu1
  have hq_eq : q = (-(u : R)) * (-(((u⁻¹ : Rˣ) : R) * q)) := by
    rw [neg_mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨v, hv⟩ : IsUnit q := hq_eq ▸ ((-u : Rˣ).isUnit).mul hu1
  have hcomm : Commute ((v⁻¹ : Rˣ) : R) q := hv ▸ (Commute.refl (v : R)).units_inv_left
  have h0 : IsUnit (0 : R) := by
    simpa [← hv] using mem_quasinilpotentSet_iff.mp hq ((v⁻¹ : Rˣ) : R) hcomm
  exact not_isUnit_zero h0

/-- In any nontrivial ring $R$, no quasi-$t$-fine element belongs to $\mathrm{J}(R)$. -/
theorem notMem_jacobson_of_isQuasiTFineElement [Nontrivial R] {x : R}
    (hx : IsQuasiTFineElement x) : x ∉ Ring.jacobson R :=
  notMem_jacobson_of_isQuasiFineElement hx.isQuasiFineElement

/-- In any nontrivial ring $R$, every quasi-fine element is nonzero. -/
theorem ne_zero_of_isQuasiFineElement [Nontrivial R] {x : R} (hx : IsQuasiFineElement x) :
    x ≠ 0 := by
  rintro rfl
  exact notMem_jacobson_of_isQuasiFineElement hx (Ring.jacobson R).zero_mem

/-- In any nontrivial ring $R$, every quasi-$t$-fine element is nonzero. -/
theorem ne_zero_of_isQuasiTFineElement [Nontrivial R] {x : R} (hx : IsQuasiTFineElement x) :
    x ≠ 0 :=
  ne_zero_of_isQuasiFineElement hx.isQuasiFineElement

end QuasinilpotentsAndElements

/-! ### Generalized quasi $t$-fine and quasi $t$-fine ring classes -/

section QuasiTFineClasses

/-- An associative unital ring $R$ is *generalized quasi $t$-fine* if every element outside the
Jacobson radical is a sum of a torsion unit and a quasinilpotent element:
$R \setminus \mathrm{J}(R) = \mathcal{T}(R) + \mathcal{Q}(R)$. -/
class IsGeneralizedQuasiTFineRing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $R \setminus \mathrm{J}(R) = \mathcal{T}(R) + \mathcal{Q}(R)$. -/
  setOf_notMem_jacobson_eq : {x : R | x ∉ Ring.jacobson R} = {x : R | IsQuasiTFineElement x}

/-- An associative unital ring $R$ is *quasi $t$-fine* if every nonzero element is a sum of a
torsion unit and a quasinilpotent element:
$R \setminus \{0\} = \mathcal{T}(R) + \mathcal{Q}(R)$. -/
class IsQuasiTFineRing (R : Type*) [Ring R] : Prop where
  /-- Exact set equality $R \setminus \{0\} = \mathcal{T}(R) + \mathcal{Q}(R)$. -/
  setOf_ne_zero_eq : {x : R | x ≠ 0} = {x : R | IsQuasiTFineElement x}

/-- Every generalized quasi $t$-fine ring is nontrivial since $1 = 1 + 0 \notin \mathrm{J}(R)$. -/
instance IsGeneralizedQuasiTFineRing.toNontrivial (R : Type*) [Ring R]
    [IsGeneralizedQuasiTFineRing R] : Nontrivial R := by
  have h1 : (1 : R) ∈ {x : R | x ∉ Ring.jacobson R} := by
    rw [IsGeneralizedQuasiTFineRing.setOf_notMem_jacobson_eq]
    exact isQuasiTFineElement_one R
  exact ⟨⟨1, 0, fun h10 ↦ h1 (h10 ▸ (Ring.jacobson R).zero_mem)⟩⟩

/-- Every quasi $t$-fine ring is nontrivial since $1 = 1 + 0 \in R \setminus \{0\}$. -/
theorem IsQuasiTFineRing.toNontrivial (R : Type*) [Ring R] [IsQuasiTFineRing R] :
    Nontrivial R := ⟨⟨1, 0, by
  change (1 : R) ∈ {x : R | x ≠ 0}
  rw [IsQuasiTFineRing.setOf_ne_zero_eq]
  exact isQuasiTFineElement_one R⟩⟩

variable {R S : Type*} [Ring R] [Ring S]

/-- Characterization of `IsGeneralizedQuasiTFineRing R` via `Nontrivial R` and quasi-$t$-fine
decomposition outside `Ring.jacobson R`. -/
theorem isGeneralizedQuasiTFineRing_iff :
    IsGeneralizedQuasiTFineRing R ↔
      Nontrivial R ∧ ∀ x : R, x ∉ Ring.jacobson R → IsQuasiTFineElement x := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ ⟨Set.ext fun x ↦ ⟨h x, notMem_jacobson_of_isQuasiTFineElement⟩⟩⟩
  have : IsGeneralizedQuasiTFineRing R := h
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : R | y ∉ Ring.jacobson R} := hx
  rwa [IsGeneralizedQuasiTFineRing.setOf_notMem_jacobson_eq] at hx'

/-- Characterization of `IsQuasiTFineRing R` via `Nontrivial R` and quasi-$t$-fine decomposition of
nonzero elements. -/
theorem isQuasiTFineRing_iff :
    IsQuasiTFineRing R ↔ Nontrivial R ∧ ∀ x : R, x ≠ 0 → IsQuasiTFineElement x := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ ⟨Set.ext fun x ↦ ⟨h x, ne_zero_of_isQuasiTFineElement⟩⟩⟩
  have : IsQuasiTFineRing R := h
  refine ⟨IsQuasiTFineRing.toNontrivial R, fun x hx ↦ ?_⟩
  have hx' : x ∈ {y : R | y ≠ 0} := hx
  rwa [IsQuasiTFineRing.setOf_ne_zero_eq] at hx'

private lemma mem_jacobson_equiv_iff (e : R ≃+* S) {x : R} :
    e x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h y ↦ ?_, fun h z ↦ ?_⟩
  · have hu : IsUnit (e (1 + y * x)) := by simpa [map_add, map_mul] using h (e y)
    simpa using hu.map (e.symm : S →+* R)
  · simpa using (h (e.symm z)).map (e : R →+* S)

private lemma isGeneralizedQuasiTFineRing_of_ringEquiv (e : R ≃+* S)
    (hR : IsGeneralizedQuasiTFineRing R) : IsGeneralizedQuasiTFineRing S := by
  obtain ⟨_, h⟩ := (isGeneralizedQuasiTFineRing_iff (R := R)).mp hR
  refine isGeneralizedQuasiTFineRing_iff.mpr ⟨(e.symm : S →+* R).domain_nontrivial, fun y hy ↦ ?_⟩
  have hx : e.symm y ∉ Ring.jacobson R := fun hxJ ↦
    hy (by simpa using (mem_jacobson_equiv_iff e).mpr hxJ)
  simpa using (RingEquiv.isQuasiTFineElement_iff e).mpr (h (e.symm y) hx)

private lemma isQuasiTFineRing_of_ringEquiv (e : R ≃+* S) (hR : IsQuasiTFineRing R) :
    IsQuasiTFineRing S := by
  obtain ⟨_, h⟩ := (isQuasiTFineRing_iff (R := R)).mp hR
  refine isQuasiTFineRing_iff.mpr ⟨(e.symm : S →+* R).domain_nontrivial, fun y hy ↦ ?_⟩
  have hx : e.symm y ≠ 0 := fun h0 ↦ hy (by simpa using congrArg e h0)
  simpa using (RingEquiv.isQuasiTFineElement_iff e).mpr (h (e.symm y) hx)

/-- Ring equivalences preserve and reflect `IsGeneralizedQuasiTFineRing`. -/
theorem RingEquiv.isGeneralizedQuasiTFineRing_iff (e : R ≃+* S) :
    IsGeneralizedQuasiTFineRing R ↔ IsGeneralizedQuasiTFineRing S :=
  ⟨isGeneralizedQuasiTFineRing_of_ringEquiv e, isGeneralizedQuasiTFineRing_of_ringEquiv e.symm⟩

/-- Ring equivalences preserve and reflect `IsQuasiTFineRing`. -/
theorem RingEquiv.isQuasiTFineRing_iff (e : R ≃+* S) :
    IsQuasiTFineRing R ↔ IsQuasiTFineRing S :=
  ⟨isQuasiTFineRing_of_ringEquiv e, isQuasiTFineRing_of_ringEquiv e.symm⟩

/-- Every generalized $t$-fine ring is a generalized quasi $t$-fine ring. -/
instance IsGeneralizedTFineRing.toIsGeneralizedQuasiTFineRing [IsGeneralizedTFineRing R] :
    IsGeneralizedQuasiTFineRing R := by
  obtain ⟨hnt, h⟩ := (isGeneralizedTFineRing_iff (R := R)).mp inferInstance
  exact isGeneralizedQuasiTFineRing_iff.mpr ⟨hnt, fun x hx ↦ (h x hx).isQuasiTFineElement⟩

/-- Every $t$-fine ring is a quasi $t$-fine ring. -/
instance IsTFineRing.toIsQuasiTFineRing [IsTFineRing R] : IsQuasiTFineRing R := by
  obtain ⟨hnt, h⟩ := (isTFineRing_iff (R := R)).mp inferInstance
  exact isQuasiTFineRing_iff.mpr ⟨hnt, fun x hx ↦ (h x hx).isQuasiTFineElement⟩

/-- In any quasi $t$-fine ring $R$, the Jacobson radical vanishes ($\mathrm{J}(R) = 0$). -/
theorem jacobson_eq_bot_of_isQuasiTFineRing [IsQuasiTFineRing R] : Ring.jacobson R = ⊥ := by
  obtain ⟨hnt, h⟩ := (isQuasiTFineRing_iff (R := R)).mp inferInstance
  refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr ?_
  by_contra hx0
  exact notMem_jacobson_of_isQuasiTFineElement (h x hx0) hx

/-- Every quasi $t$-fine ring is a generalized quasi $t$-fine ring ($\mathrm{J}(R) = 0$). -/
instance IsQuasiTFineRing.toIsGeneralizedQuasiTFineRing [IsQuasiTFineRing R] :
    IsGeneralizedQuasiTFineRing R := by
  obtain ⟨hnt, h⟩ := (isQuasiTFineRing_iff (R := R)).mp inferInstance
  have hJ : Ring.jacobson R = ⊥ := jacobson_eq_bot_of_isQuasiTFineRing
  exact isGeneralizedQuasiTFineRing_iff.mpr
    ⟨hnt, fun x hx ↦ h x (by rwa [hJ, Ideal.mem_bot] at hx)⟩

/-- A ring $R$ is quasi $t$-fine if and only if $R$ is generalized quasi $t$-fine and
$\mathrm{J}(R) = 0$. -/
theorem isQuasiTFineRing_iff_isGeneralizedQuasiTFineRing_and_jacobson_eq_bot :
    IsQuasiTFineRing R ↔ IsGeneralizedQuasiTFineRing R ∧ Ring.jacobson R = ⊥ := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hJ⟩ ↦ ⟨?_⟩⟩
  · have : IsQuasiTFineRing R := h
    exact ⟨inferInstance, jacobson_eq_bot_of_isQuasiTFineRing⟩
  · exact (show {x : R | x ≠ 0} = {x : R | x ∉ Ring.jacobson R} by ext x; simp [hJ]).trans
      hG.setOf_notMem_jacobson_eq

end QuasiTFineClasses

/-! ### Separating commutative local examples in positive and zero characteristic -/

section SeparatingExamples

private lemma mem_jacobson_powerSeries_of_constantCoeff_zero {F : Type*} [Field F]
    {f : PowerSeries F} (hf : PowerSeries.constantCoeff f = 0) :
    f ∈ Ring.jacobson (PowerSeries F) :=
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun g ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul, hf, mul_zero, add_zero]
    exact isUnit_one

/-- Over any finite field $F$, the formal power series ring $F\llbracket X \rrbracket$
(`PowerSeries F`) is a generalized quasi $t$-fine ring that is not a generalized $t$-fine ring. -/
theorem isGeneralizedQuasiTFineRing_powerSeries_and_not_isGeneralizedTFineRing
    (F : Type*) [Field F] [Finite F] :
    IsGeneralizedQuasiTFineRing (PowerSeries F) ∧ ¬ IsGeneralizedTFineRing (PowerSeries F) := by
  refine ⟨isGeneralizedQuasiTFineRing_iff.mpr ⟨inferInstance, fun f hf ↦ ?_⟩,
    not_isGeneralizedTFineRing_powerSeries_of_field F⟩
  have hu₀ : PowerSeries.constantCoeff f ≠ 0 :=
    fun h0 ↦ hf (mem_jacobson_powerSeries_of_constantCoeff_zero h0)
  let uF : Fˣ := Units.mk0 (PowerSeries.constantCoeff f) hu₀
  let u : (PowerSeries F)ˣ := Units.map (PowerSeries.C (R := F)).toMonoidHom uF
  have hu : IsOfFinOrder u :=
    (Units.map (PowerSeries.C (R := F)).toMonoidHom).isOfFinOrder (isOfFinOrder_of_finite uF)
  let q : PowerSeries F := f - PowerSeries.C (PowerSeries.constantCoeff f)
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
  exact ⟨u, hu, q, jacobson_subset_quasinilpotentSet (mem_jacobson_powerSeries_of_constantCoeff_zero
    hq0), add_sub_cancel (PowerSeries.C (PowerSeries.constantCoeff f)) f⟩

/-- The principal ideal $2\mathbb{Z} = \langle 2 \rangle \subseteq \mathbb{Z}$ is prime. -/
instance isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two

/-- The localization $\mathbb{Z}_{(2)} = \mathrm{Localization.AtPrime}\;\langle 2 \rangle$ of
$\mathbb{Z}$ at the prime $2$ is a local JU (hence WJU) ring of characteristic $0$ that is
generalized quasi $t$-fine but not generalized $t$-fine. -/
theorem isGeneralizedQuasiTFineRing_localization_two_and_not_isGeneralizedTFineRing :
    CharZero (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      IsLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      IsJURing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      IsWJURing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      IsGeneralizedQuasiTFineRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      ¬ IsGeneralizedTFineRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let Z2 := Localization.AtPrime P
  have hinj : Function.Injective (algebraMap ℤ Z2) :=
    IsLocalization.injective Z2 P.primeCompl_le_nonZeroDivisors
  have hchar0 : CharZero Z2 := ⟨fun m n hmn ↦
    Nat.cast_injective (hinj (by rw [map_natCast, map_natCast, hmn]))⟩
  have hloc : IsLocalRing Z2 := inferInstance
  have hJU : IsJURing Z2 := isJURing_iff.mpr fun u ↦ by
    obtain ⟨a, s, hus⟩ := IsLocalization.exists_mk'_eq P.primeCompl (u : Z2)
    have ha_compl : a ∈ P.primeCompl :=
      (IsLocalization.AtPrime.isUnit_mk'_iff Z2 P a s).mp (hus ▸ u.isUnit)
    have ha_ndvd : ¬ ((2 : ℤ) ∣ a) := fun hdvd ↦ ha_compl (Ideal.mem_span_singleton.mpr hdvd)
    have hs_ndvd : ¬ ((2 : ℤ) ∣ (s : ℤ)) := fun hdvd ↦ s.2 (Ideal.mem_span_singleton.mpr hdvd)
    have hdvd_sub : (2 : ℤ) ∣ (a - (s : ℤ)) := by omega
    have hsub_eq : (u : Z2) - 1 = IsLocalization.mk' Z2 (a - (s : ℤ)) s :=
      (IsLocalization.map_units Z2 s).mul_right_cancel <| by
        rw [sub_mul, one_mul, ← hus, IsLocalization.mk'_spec, IsLocalization.mk'_spec, map_sub]
    rw [hsub_eq]
    refine TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hunit ↦ ?_
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Z2 P (a - (s : ℤ)) s).mp hunit)
      (Ideal.mem_span_singleton.mpr hdvd_sub)
  have hWJU : IsWJURing Z2 := hJU.toIsWJURing
  have hGQTF : IsGeneralizedQuasiTFineRing Z2 :=
    isGeneralizedQuasiTFineRing_iff.mpr ⟨inferInstance, fun x hx ↦ by
      obtain ⟨v, rfl⟩ : IsUnit x :=
        by_contra fun hnu ↦ hx (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu)
      exact ⟨1, IsOfFinOrder.one, (v : Z2) - 1,
        jacobson_subset_quasinilpotentSet (isJURing_iff.mp hJU v), add_sub_cancel 1 (v : Z2)⟩⟩
  have hnotGTF : ¬ IsGeneralizedTFineRing Z2 := fun hGTF ↦ by
    have : IsGeneralizedTFineRing Z2 := hGTF
    exact lt_irrefl 0 (ringChar.eq_zero (R := Z2) ▸ ringChar_pos_of_isGeneralizedTFineRing)
  exact ⟨hchar0, hloc, hJU, hWJU, hGQTF, hnotGTF⟩

end SeparatingExamples

/-! ### Locality of the center and nil-ideal lifting in positive characteristic -/

section CenterAndNilExtensions

/-- If $R$ is a generalized quasi $t$-fine ring, then its center $C(R)$ (`Subring.center R`) is a
local ring. -/
theorem isLocalRing_center_of_isGeneralizedQuasiTFineRing {R : Type*} [Ring R]
    [IsGeneralizedQuasiTFineRing R] : IsLocalRing (Subring.center R) := by
  have hntC : Nontrivial (Subring.center R) := ⟨⟨1, 0, Subtype.coe_ne_coe.mp one_ne_zero⟩⟩
  have hunit_of_notMem : ∀ r : Subring.center R, (r : R) ∉ Ring.jacobson R → IsUnit r := by
    intro r hrJ
    obtain ⟨u, _, q, hq, huq⟩ :=
      ((isGeneralizedQuasiTFineRing_iff (R := R)).mp inferInstance).2 (r : R) hrJ
    have hru_inv : Commute ((u⁻¹ : Rˣ) : R) (r : R) :=
      Subring.mem_center_iff.mp r.2 ((u⁻¹ : Rˣ) : R)
    have hcomm : Commute (-((u⁻¹ : Rˣ) : R)) q :=
      (eq_sub_of_add_eq' huq ▸ hru_inv.sub_right (Commute.refl (u : R)).units_inv_left).neg_left
    have hu_one_add : IsUnit (1 + ((u⁻¹ : Rˣ) : R) * q) := by
      simpa [sub_eq_add_neg, neg_mul] using
        mem_quasinilpotentSet_iff.mp hq (-((u⁻¹ : Rˣ) : R)) hcomm
    have hr_eq : (r : R) = (u : R) * (1 + ((u⁻¹ : Rˣ) : R) * q) := by
      rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, huq]
    exact (isUnit_map_iff (Subring.center R).subtype r).mp
      (by change IsUnit (r : R); rw [hr_eq]; exact u.isUnit.mul hu_one_add)
  refine @IsLocalRing.of_nonunits_add (Subring.center R) _ hntC fun a b ha hb hab ↦ ?_
  have haJ : (a : R) ∈ Ring.jacobson R := by_contra fun h ↦ ha (hunit_of_notMem a h)
  have hbJ : (b : R) ∈ Ring.jacobson R := by_contra fun h ↦ hb (hunit_of_notMem b h)
  obtain ⟨u, hu⟩ := hab.map (Subring.center R).subtype
  exact notMem_jacobson_of_isQuasiFineElement
    ⟨u, 0, zero_mem_quasinilpotentSet R, by rw [add_zero, hu]; rfl⟩
    ((Ring.jacobson R).add_mem haJ hbJ)

/-- Let $R$ be a ring of positive characteristic and $f : R \to+* S$ a surjective ring homomorphism
whose kernel is nil. If $S$ is a generalized quasi $t$-fine ring, then so is $R$. -/
theorem isGeneralizedQuasiTFineRing_of_surjective_of_ker_nil {R S : Type*} [Ring R] [Ring S]
    [IsGeneralizedQuasiTFineRing S] (hchar : 0 < ringChar R) (f : R →+* S)
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, IsNilpotent x) :
    IsGeneralizedQuasiTFineRing R := by
  have : Nontrivial R := f.domain_nontrivial
  have hkerJ : RingHom.ker f ≤ Ring.jacobson R := le_jacobson_of_forall_isNilpotent hker
  have : IsLocalHom f := Ring.isLocalHom_of_surjective_of_ker_le_jacobson hf hkerJ
  refine isGeneralizedQuasiTFineRing_iff.mpr ⟨inferInstance, fun a ha ↦ ?_⟩
  have hfa : f a ∉ Ring.jacobson S := fun hfa ↦ ha <|
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦
      (isUnit_map_iff f (1 + y * a)).mp (by
        simpa [map_add, map_mul] using
          TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hfa (f y))
  obtain ⟨ubar, hubar, qbar, hqbar, huqbar⟩ :=
    ((isGeneralizedQuasiTFineRing_iff (R := S)).mp inferInstance).2 (f a) hfa
  obtain ⟨u₀, hu₀⟩ := hf (ubar : S)
  obtain ⟨u, rfl⟩ : IsUnit u₀ := (isUnit_map_iff f u₀).mp (hu₀ ▸ ubar.isUnit)
  have hfq : f (a - (u : R)) = qbar := by
    rw [map_sub, hu₀, ← huqbar, add_sub_cancel_left]
  have hq_quasi : a - (u : R) ∈ quasinilpotentSet R :=
    mem_quasinilpotentSet_iff.mpr fun x hx ↦ (isUnit_map_iff f (1 - x * (a - (u : R)))).mp <| by
      rw [map_sub, map_one, map_mul, hfq]
      exact mem_quasinilpotentSet_iff.mp hqbar (f x) (hfq ▸ hx.map f)
  obtain ⟨t, ht_pos, hubart⟩ := isOfFinOrder_iff_pow_eq_one.mp hubar
  have hc_ker : (u : R) ^ t - 1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, hu₀, ← Units.val_pow_eq_pow_val, hubart,
      Units.val_one, sub_self]
  obtain ⟨w, hw_fin, hw_eq⟩ := isOfFinOrder_unit_one_add_of_ringChar_pos hchar (hker _ hc_ker)
  have hut_eq : u ^ t = w := Units.ext (by rw [Units.val_pow_eq_pow_val, hw_eq, add_sub_cancel])
  obtain ⟨k, hk_pos, hwk⟩ := isOfFinOrder_iff_pow_eq_one.mp (hut_eq ▸ hw_fin)
  exact ⟨u, isOfFinOrder_iff_pow_eq_one.mpr ⟨t * k, mul_pos ht_pos hk_pos, by rwa [pow_mul]⟩,
    a - (u : R), hq_quasi, add_sub_cancel (u : R) a⟩

/-- Let $R$ be a ring of positive characteristic and $I$ a nil two-sided ideal of $R$. If $R / I$
is a generalized quasi $t$-fine ring, then so is $R$. -/
theorem isGeneralizedQuasiTFineRing_of_quotient_of_forall_isNilpotent {R : Type*} [Ring R]
    (hchar : 0 < ringChar R) (I : Ideal R) [I.IsTwoSided]
    [IsGeneralizedQuasiTFineRing (R ⧸ I)] (hI : ∀ x ∈ I, IsNilpotent x) :
    IsGeneralizedQuasiTFineRing R :=
  isGeneralizedQuasiTFineRing_of_surjective_of_ker_nil hchar (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

end CenterAndNilExtensions

/-! ### Generalized quasi $t$-fine group rings -/

section GroupRings

private lemma augmentation_surjective (R G : Type*) [Semiring R] [Monoid G] :
    Function.Surjective (MonoidAlgebra.augmentation R G) :=
  fun r ↦ ⟨MonoidAlgebra.single 1 r, MonoidAlgebra.augmentation_single R 1 r⟩

/-- If $R$ is a generalized quasi $t$-fine ring and $G$ is a locally finite $p$-group for some
prime $p \in \mathrm{Nil}(R)$, then the group ring $RG$ (`MonoidAlgebra R G`) is a generalized
quasi $t$-fine ring. -/
theorem isGeneralizedQuasiTFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup {R G : Type*}
    [Ring R] [IsGeneralizedQuasiTFineRing R] [Group G] [TauCeti.Group.IsLocallyFinite G] {p : ℕ}
    (hp : p.Prime) (hpR : (p : R) ∈ nilpotentSet R) (hG : IsPGroup p G) :
    IsGeneralizedQuasiTFineRing (MonoidAlgebra R G) := by
  obtain ⟨k, hpk⟩ := mem_nilpotentSet_iff.mp hpR
  have hp_cast : ((p ^ k : ℕ) : MonoidAlgebra R G) = 0 := by
    rw [Nat.cast_pow, MonoidAlgebra.natCast_def, MonoidAlgebra.single_pow, one_pow, hpk,
      MonoidAlgebra.single_zero]
  have hchar : 0 < ringChar (MonoidAlgebra R G) :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (pow_pos hp.pos k).ne'
      ((ringChar.spec (MonoidAlgebra R G) (p ^ k)).mp hp_cast))
  exact isGeneralizedQuasiTFineRing_of_surjective_of_ker_nil hchar
    (MonoidAlgebra.augmentation R G) (augmentation_surjective R G) fun _ ↦
      isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup hp
        (mem_nilpotentSet_iff.mp hpR) hG

private lemma augmentation_mem_quasinilpotentSet_of_commRing {R G : Type*} [CommRing R] [Monoid G]
    {q : MonoidAlgebra R G} (hq : q ∈ quasinilpotentSet (MonoidAlgebra R G)) :
    MonoidAlgebra.augmentation R G q ∈ quasinilpotentSet R := by
  refine mem_quasinilpotentSet_iff.mpr fun x _ ↦ ?_
  have hcomm : Commute (MonoidAlgebra.single (1 : G) x) q := Algebra.commutes x q
  have hu := (mem_quasinilpotentSet_iff.mp hq (MonoidAlgebra.single (1 : G) x) hcomm).map
    (MonoidAlgebra.augmentation R G)
  rwa [map_sub, map_one, map_mul, MonoidAlgebra.augmentation_single] at hu

private lemma isQuasiTFineElement_augmentation_of_commRing {R G : Type*} [CommRing R] [Monoid G]
    {α : MonoidAlgebra R G} (hα : IsQuasiTFineElement α) :
    IsQuasiTFineElement (MonoidAlgebra.augmentation R G α) := by
  let ε := MonoidAlgebra.augmentation R G
  obtain ⟨u, hu, q, hq, rfl⟩ := hα
  exact ⟨Units.map ε.toMonoidHom u, (Units.map ε.toMonoidHom).isOfFinOrder hu, ε q,
    augmentation_mem_quasinilpotentSet_of_commRing hq, (map_add ε _ q).symm⟩

/-- Over any commutative ring $R$ and nontrivial group $G$, if the group ring $RG$
(`MonoidAlgebra R G`) is a generalized quasi $t$-fine ring, then $R$ is a generalized quasi
$t$-fine ring and $G$ is a $p$-group for some prime $p \in \mathrm{J}(R)$. -/
theorem isGeneralizedQuasiTFineRing_and_exists_prime_isPGroup_of_monoidAlgebra {R G : Type*}
    [CommRing R] [Group G] [Nontrivial G] [IsGeneralizedQuasiTFineRing (MonoidAlgebra R G)] :
    IsGeneralizedQuasiTFineRing R ∧
      ∃ p : ℕ, p.Prime ∧ (p : R) ∈ Ring.jacobson R ∧ IsPGroup p G := by
  let ε := MonoidAlgebra.augmentation R G
  let ι : R →+* MonoidAlgebra R G := MonoidAlgebra.singleOneRingHom
  have : Nontrivial R := ι.domain_nontrivial
  have hε_ι : ∀ r : R, ε (ι r) = r := fun r ↦ MonoidAlgebra.augmentation_single R 1 r
  have hR : IsGeneralizedQuasiTFineRing R :=
    isGeneralizedQuasiTFineRing_iff.mpr ⟨inferInstance, fun a ha ↦ by
      have hιa : ι a ∉ Ring.jacobson (MonoidAlgebra R G) := fun hJ ↦ ha <|
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ by
          have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ (ι y)).map ε
          rwa [map_add, map_one, map_mul, hε_ι, hε_ι] at hu
      have hdec :=
        ((isGeneralizedQuasiTFineRing_iff (R := MonoidAlgebra R G)).mp inferInstance).2 (ι a) hιa
      exact hε_ι a ▸ isQuasiTFineElement_augmentation_of_commRing hdec⟩
  have hΔ : RingHom.ker ε ≤ Ring.jacobson (MonoidAlgebra R G) := fun α hα ↦ by
    by_contra hαJ
    have hdec :=
      ((isGeneralizedQuasiTFineRing_iff (R := MonoidAlgebra R G)).mp inferInstance).2 α hαJ
    exact ne_zero_of_isQuasiTFineElement (isQuasiTFineElement_augmentation_of_commRing hdec)
      (RingHom.mem_ker.mp hα)
  exact ⟨hR, exists_prime_mem_jacobson_and_isPGroup_of_ker_augmentation_le_jacobson hΔ⟩

/-- Over any field $F$ and nontrivial locally finite group $G$, the group algebra $FG$
(`MonoidAlgebra F G`) is generalized quasi $t$-fine if and only if $F$ is a locally finite field
and $G$ is a $p$-group for some prime $p = \mathrm{char}(F)$. -/
theorem isGeneralizedQuasiTFineRing_monoidAlgebra_field_iff {F G : Type*} [Field F] [Group G]
    [Nontrivial G] [TauCeti.Group.IsLocallyFinite G] :
    IsGeneralizedQuasiTFineRing (MonoidAlgebra F G) ↔
      IsLocallyFiniteField F ∧ ∃ p : ℕ, p.Prime ∧ p = ringChar F ∧ IsPGroup p G := by
  refine ⟨fun hFG ↦ ?_, fun ⟨hLF, p, hp, hp_char, hG⟩ ↦ ?_⟩
  · have : IsGeneralizedQuasiTFineRing (MonoidAlgebra F G) := hFG
    obtain ⟨hF, p, hp, hpJ, hG⟩ :=
      isGeneralizedQuasiTFineRing_and_exists_prime_isPGroup_of_monoidAlgebra (R := F) (G := G)
    have hJF : Ring.jacobson F = ⊥ := jacobson_eq_bot_of_isSimpleRing
    have hLF : IsLocallyFiniteField F := isLocallyFiniteField_iff_isMulTorsion_units.mpr fun v ↦ by
      have hvJ : (v : F) ∉ Ring.jacobson F := by rw [hJF, Ideal.mem_bot]; exact v.ne_zero
      obtain ⟨u, hu, q, hq, huq⟩ := (isGeneralizedQuasiTFineRing_iff.mp hF).2 (v : F) hvJ
      have hq0 : q = 0 := by
        rw [quasinilpotentSet_eq_jacobson, SetLike.mem_coe, hJF, Ideal.mem_bot] at hq
        exact hq
      rw [hq0, add_zero] at huq
      exact Units.ext huq.symm ▸ hu
    have hp0 : (p : F) = 0 := Ideal.mem_bot.mp (hJF ▸ hpJ)
    have hdvd : ringChar F ∣ p := (ringChar.spec F p).mp hp0
    have hp_char : p = ringChar F := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exfalso
        have h10 : (1 : F) = 0 := by
          simpa [h1] using (ringChar.Nat.cast_ringChar : ((ringChar F : ℕ) : F) = 0)
        exact one_ne_zero h10
      · exact hp'.symm
    exact ⟨hLF, p, hp, hp_char, hG⟩
  · have : IsTFineRing F := isLocallyFiniteField_iff_isTFineRing.mp hLF
    have hp0 : (p : F) ∈ nilpotentSet F := by
      rw [mem_nilpotentSet_iff, hp_char, ringChar.Nat.cast_ringChar]
      exact IsNilpotent.zero
    exact isGeneralizedQuasiTFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup hp hp0 hG

/-- Over any field $F$ and nontrivial locally finite group $G$, if $FG$ (`MonoidAlgebra F G`) is
generalized quasi $t$-fine, then $FG$ is a local ring. -/
theorem isLocalRing_monoidAlgebra_of_isGeneralizedQuasiTFineRing {F G : Type*} [Field F] [Group G]
    [Nontrivial G] [TauCeti.Group.IsLocallyFinite G]
    [IsGeneralizedQuasiTFineRing (MonoidAlgebra F G)] :
    IsLocalRing (MonoidAlgebra F G) := by
  obtain ⟨_, p, hp, hp_char, hG⟩ :=
    isGeneralizedQuasiTFineRing_monoidAlgebra_field_iff.mp (inferInstance :
      IsGeneralizedQuasiTFineRing (MonoidAlgebra F G))
  have hp_nil : IsNilpotent (p : F) := by
    rw [hp_char, ringChar.Nat.cast_ringChar]
    exact IsNilpotent.zero
  let ε := MonoidAlgebra.augmentation F G
  have hkerJ : RingHom.ker ε ≤ Ring.jacobson (MonoidAlgebra F G) :=
    le_jacobson_of_forall_isNilpotent fun _ ↦
      isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup hp hp_nil hG
  have : IsLocalHom ε :=
    Ring.isLocalHom_of_surjective_of_ker_le_jacobson (augmentation_surjective F G) hkerJ
  refine IsLocalRing.of_nonunits_add fun a b ha hb hab ↦ ?_
  have hεa : ε a = 0 := by_contra fun h0 ↦ ha ((isUnit_map_iff ε a).mp (IsUnit.mk0 (ε a) h0))
  have hεb : ε b = 0 := by_contra fun h0 ↦ hb ((isUnit_map_iff ε b).mp (IsUnit.mk0 (ε b) h0))
  have hεab : IsUnit (ε (a + b)) := hab.map ε
  rw [map_add, hεa, hεb, add_zero] at hεab
  exact not_isUnit_zero hεab

/-- Noncommutative non-generalized-$t$-fine intended-domain witness: over the formal power series
ring $\mathbb{F}_2\llbracket X \rrbracket$ (`PowerSeries (ZMod 2)`) and the non-abelian dihedral
$2$-group $D_8$ (`DihedralGroup 4`), the group ring
$\mathbb{F}_2\llbracket X \rrbracket[D_8]$ is generalized quasi $t$-fine but not generalized
$t$-fine. -/
theorem isGeneralizedQuasiTFineRing_monoidAlgebra_powerSeries_zmod_two_dihedral_four :
    IsGeneralizedQuasiTFineRing (MonoidAlgebra (PowerSeries (ZMod 2)) (DihedralGroup 4)) ∧
      ¬ IsGeneralizedTFineRing (MonoidAlgebra (PowerSeries (ZMod 2)) (DihedralGroup 4)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hGQTF, hnotGTF⟩ :=
    isGeneralizedQuasiTFineRing_powerSeries_and_not_isGeneralizedTFineRing (ZMod 2)
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]
    norm_num
  have : Finite (DihedralGroup 4) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have : Nontrivial (DihedralGroup 4) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  have h2_nil : ((2 : ℕ) : PowerSeries (ZMod 2)) ∈ nilpotentSet (PowerSeries (ZMod 2)) := by
    rw [mem_nilpotentSet_iff]
    have h20 : ((2 : ℕ) : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := ZMod 2)),
        (by decide : ((2 : ℕ) : ZMod 2) = 0), map_zero]
    rw [h20]
    exact IsNilpotent.zero
  refine ⟨isGeneralizedQuasiTFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup
    Nat.prime_two h2_nil (IsPGroup.of_card hcard), fun hGTF ↦ ?_⟩
  have : IsGeneralizedTFineRing (MonoidAlgebra (PowerSeries (ZMod 2)) (DihedralGroup 4)) := hGTF
  exact hnotGTF (isGeneralizedTFineRing_and_exists_prime_isPGroup_of_monoidAlgebra
    (R := PowerSeries (ZMod 2)) (G := DihedralGroup 4)).1

end GroupRings

/-! ### Open problems on quasi $t$-fine and generalized quasi $t$-fine rings -/

section OpenProblems

/-- Open question posed at the end of Bien–Danchev–Ramezan-Nassab (`arXiv:2609.19882`): whether
there exists an associative unital ring in `Type u` that is quasi $t$-fine but not fine. -/
def ExistsNonFineQuasiTFineRing : Prop :=
  ∃ (R : Type u) (inst : Ring R), @IsQuasiTFineRing R inst ∧ ¬ @IsFineRing R inst

/-- Propositional equality expansion of `ExistsNonFineQuasiTFineRing`. -/
theorem existsNonFineQuasiTFineRing_def :
    ExistsNonFineQuasiTFineRing.{u} =
      (∃ (R : Type u) (inst : Ring R), @IsQuasiTFineRing R inst ∧ ¬ @IsFineRing R inst) := by rfl

/-- Defining equivalence for `ExistsNonFineQuasiTFineRing`. -/
theorem existsNonFineQuasiTFineRing_iff :
    ExistsNonFineQuasiTFineRing.{u} ↔
      ∃ (R : Type u) (inst : Ring R), @IsQuasiTFineRing R inst ∧ ¬ @IsFineRing R inst := by rfl

/-- Open question posed at the end of Bien–Danchev–Ramezan-Nassab (`arXiv:2609.19882`): whether
there exists an associative unital ring in `Type u` that is generalized quasi $t$-fine but not
generalized fine. -/
def ExistsNonGeneralizedFineGeneralizedQuasiTFineRing : Prop :=
  ∃ (R : Type u) (inst : Ring R),
    @IsGeneralizedQuasiTFineRing R inst ∧ ¬ @IsGeneralizedFineRing R inst

/-- Propositional equality expansion of `ExistsNonGeneralizedFineGeneralizedQuasiTFineRing`. -/
theorem existsNonGeneralizedFineGeneralizedQuasiTFineRing_def :
    ExistsNonGeneralizedFineGeneralizedQuasiTFineRing.{u} =
      (∃ (R : Type u) (inst : Ring R),
        @IsGeneralizedQuasiTFineRing R inst ∧ ¬ @IsGeneralizedFineRing R inst) := by rfl

/-- Defining equivalence for `ExistsNonGeneralizedFineGeneralizedQuasiTFineRing`. -/
theorem existsNonGeneralizedFineGeneralizedQuasiTFineRing_iff :
    ExistsNonGeneralizedFineGeneralizedQuasiTFineRing.{u} ↔
      ∃ (R : Type u) (inst : Ring R),
        @IsGeneralizedQuasiTFineRing R inst ∧ ¬ @IsGeneralizedFineRing R inst := by rfl

/-- Any quasi $t$-fine ring that is not fine is also a generalized quasi $t$-fine ring that is not
generalized fine, reflecting the conditional ordering of the two open questions. -/
theorem ExistsNonFineQuasiTFineRing.existsNonGeneralizedFineGeneralizedQuasiTFineRing
    (h : ExistsNonFineQuasiTFineRing.{u}) :
    ExistsNonGeneralizedFineGeneralizedQuasiTFineRing.{u} := by
  obtain ⟨R, inst, hQTF, hnotF⟩ := h
  let _ : Ring R := inst
  let _ : IsQuasiTFineRing R := hQTF
  refine ⟨R, inst, inferInstance, fun hGF ↦ hnotF ?_⟩
  exact isFineRing_iff_isGeneralizedFineRing_and_jacobson_eq_bot.mpr
    ⟨hGF, jacobson_eq_bot_of_isQuasiTFineRing⟩

end OpenProblems

end Papers.arxiv_2609_19882
