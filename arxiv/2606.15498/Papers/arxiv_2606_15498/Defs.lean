module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import PaperLib.RingTheory.SimpleModule.ExactAlgebra
public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.DualNumber
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Inclusion Graph of Annihilators and Annihilator Graph of a Commutative Ring

This module formalizes the foundational definitions, graph isomorphisms, and shared
ring-theoretic lemmas for `arXiv:2606.15498v1` (*Inclusion graph of annihilators in a
commutative ring* by Hana Safari, Farzad Shaveisi, and Reza Nikandish) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2606_15498.elemAnn`, `Papers.arxiv_2606_15498.setAnn`,
  `Papers.arxiv_2606_15498.moduleZeroDivisors`: point annihilators $\mathrm{ann}_R(x)$, subset
  annihilators $\mathrm{ann}_R(A)$, and module zero-divisor sets $Z_R(N)$.
* `Papers.arxiv_2606_15498.inclusionAnnGraph`, `Papers.arxiv_2606_15498.annihilatorGraph`:
  the inclusion graph of annihilators $\Gamma'(R)$ and Badawi's annihilator graph $AG(R)$ on the
  nonzero zero-divisor set `Ring.nonZeroZeroDivisors R` ($Z(R)^*$).
* `Papers.arxiv_2606_15498.annihilatorIdealSet`,
  `Papers.arxiv_2606_15498.pointAssociatedPrimes`,
  `Papers.arxiv_2606_15498.maximalIdeals`: the family
  $\Sigma = \{\mathrm{ann}_R(x) \mid x \in Z(R)^*\}$ of nonzero zero-divisor annihilators,
  point-annihilator associated primes $\mathrm{Ass}(R)$, and maximal ideals $\mathrm{Max}(R)$.
* `Papers.arxiv_2606_15498.inclusionAnnGraphIso`,
  `Papers.arxiv_2606_15498.annihilatorGraphIso`,
  `Papers.arxiv_2606_15498.complAnnihilatorGraphIso`: graph isomorphisms induced by ring
  isomorphisms `R ≃+* S`.
* Shared commutative-algebraic lemmas: two-ideal union avoidance
  (`ideal_le_or_le_of_subset_union`), Huckaba's minimal-prime zero-divisor theorems
  (`minimalPrime_subset_zeroDivisors`, `iUnion_minimalPrimes_eq_zeroDivisors`,
  `exists_mem_elemAnn_notMem_of_mem_minimalPrimes`), Ganesan's finiteness theorem
  (`finite_of_finite_zeroDivisors`), idempotent product decomposition
  (`exists_prod_of_not_isIndecomposableRing`), and the four-element local ring classification
  (`equiv_zmod4_or_quotientSpanXSq_of_nonZeroZeroDivisors_eq_singleton`).

## Source correspondence

* `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`):
  * Section 1 (`InclusionGraph-Annihilators.tex:139-148`): standing notation $\mathrm{Min}(R)$,
    $\mathrm{Max}(R)$, $\mathrm{Ass}(R)$, $Z(R)$, $Z(R)^*$, $\mathrm{Nil}(R)$,
    $\mathrm{ann}_R(A)$, $AG(R)$, and $\Gamma'(R)$.
  * Section 4 (`InclusionGraph-Annihilators.tex:457`): $\Sigma = \{\mathrm{ann}_R(x) \mid
    x \in Z(R)^*\}$.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in downstream sections.
-/

public section

namespace Papers.arxiv_2606_15498

open Polynomial

universe u

/-! ### 1. Point Annihilators, Subset Annihilators, and Module Zero Divisors -/

section Annihilators

variable (R : Type*) [CommSemiring R]

/-- The point annihilator ideal $\mathrm{ann}_R(x) = \{r \in R \mid r x = 0\}$ of $x \in R$. -/
def elemAnn (x : R) : Ideal R := Submodule.colon (⊥ : Ideal R) {x}

/-- Definitional unfolding of `elemAnn`. -/
theorem elemAnn_def (x : R) : elemAnn R x = Submodule.colon (⊥ : Ideal R) {x} := by rfl

/-- The subset annihilator ideal $\mathrm{ann}_R(A) = \{r \in R \mid \forall a \in A,\; r a = 0\}$
of $A \subseteq R$. -/
def setAnn (A : Set R) : Ideal R := Submodule.colon (⊥ : Ideal R) A

/-- Definitional unfolding of `setAnn`. -/
theorem setAnn_def (A : Set R) : setAnn R A = Submodule.colon (⊥ : Ideal R) A := by rfl

/-- The set $Z_R(N) = \{r \in R \mid \exists m \in N \setminus \{0\},\; r \cdot m = 0\}$ of zero
divisors of $R$ acting on a submodule $N \subseteq M$. -/
def moduleZeroDivisors {M : Type*} [AddCommMonoid M] [Module R M] (N : Submodule R M) : Set R :=
  {r : R | ∃ m ∈ N, m ≠ 0 ∧ r • m = 0}

/-- Definitional unfolding of `moduleZeroDivisors`. -/
theorem moduleZeroDivisors_def {M : Type*} [AddCommMonoid M] [Module R M] (N : Submodule R M) :
    moduleZeroDivisors R N = {r : R | ∃ m ∈ N, m ≠ 0 ∧ r • m = 0} := by rfl

variable {R}

@[simp, grind =] theorem mem_elemAnn_iff {r x : R} : r ∈ elemAnn R x ↔ r * x = 0 := by
  simp [elemAnn, Submodule.mem_colon_singleton]

theorem mem_elemAnn_iff_mul_right {r x : R} : r ∈ elemAnn R x ↔ x * r = 0 := by
  rw [mem_elemAnn_iff, mul_comm]

@[simp, grind =] theorem mem_setAnn_iff {A : Set R} {r : R} :
    r ∈ setAnn R A ↔ ∀ a ∈ A, r * a = 0 := by
  simp [setAnn, Submodule.mem_colon]

@[simp] theorem setAnn_singleton (x : R) : setAnn R {x} = elemAnn R x := by rfl

@[simp, grind =] theorem mem_moduleZeroDivisors_iff {M : Type*} [AddCommMonoid M] [Module R M]
    {N : Submodule R M} {r : R} :
    r ∈ moduleZeroDivisors R N ↔ ∃ m ∈ N, m ≠ 0 ∧ r • m = 0 := by rfl

theorem mem_moduleZeroDivisors_ideal_iff {I : Ideal R} {r : R} :
    r ∈ moduleZeroDivisors R I ↔ ∃ a ∈ I, a ≠ 0 ∧ r * a = 0 := by rfl

@[simp] theorem elemAnn_zero : elemAnn R (0 : R) = ⊤ := by ext r; simp
@[simp] theorem elemAnn_one : elemAnn R (1 : R) = ⊥ := by ext r; simp

theorem elemAnn_eq_top_iff {x : R} : elemAnn R x = ⊤ ↔ x = 0 := by
  rw [Ideal.eq_top_iff_one, mem_elemAnn_iff, one_mul]

theorem elemAnn_ne_top_iff {x : R} : elemAnn R x ≠ ⊤ ↔ x ≠ 0 := elemAnn_eq_top_iff.not

theorem elemAnn_eq_bot_iff_notMem_zeroDivisors {x : R} :
    elemAnn R x = ⊥ ↔ x ∉ Ring.zeroDivisors R := by
  rw [eq_bot_iff, Ring.mem_zeroDivisors_iff]
  push Not
  constructor
  · intro h s hs hxs
    have hmem : s ∈ (⊥ : Ideal R) := h (mem_elemAnn_iff.mpr (mul_comm x s ▸ hxs))
    exact hs ((Submodule.mem_bot (R := R)).mp hmem)
  · intro h r hr
    rw [Submodule.mem_bot]
    by_contra hr0
    exact h r hr0 (mul_comm r x ▸ mem_elemAnn_iff.mp hr)

theorem elemAnn_ne_bot_iff_mem_zeroDivisors {x : R} :
    elemAnn R x ≠ ⊥ ↔ x ∈ Ring.zeroDivisors R := by
  rw [ne_eq, elemAnn_eq_bot_iff_notMem_zeroDivisors, not_not]

theorem elemAnn_le_elemAnn_mul_right (x y : R) : elemAnn R x ≤ elemAnn R (x * y) := by
  intro r hr
  rw [mem_elemAnn_iff] at hr ⊢
  rw [← mul_assoc, hr, zero_mul]

theorem elemAnn_le_elemAnn_mul_left (x y : R) : elemAnn R y ≤ elemAnn R (x * y) := by
  rw [mul_comm]
  exact elemAnn_le_elemAnn_mul_right y x

theorem union_elemAnn_subset_elemAnn_mul (x y : R) :
    (elemAnn R x : Set R) ∪ (elemAnn R y : Set R) ⊆ (elemAnn R (x * y) : Set R) := by
  rintro r (hr | hr)
  · exact elemAnn_le_elemAnn_mul_right x y hr
  · exact elemAnn_le_elemAnn_mul_left x y hr

theorem coe_elemAnn_subset_zeroDivisors {x : R} (hx : x ≠ 0) :
    (elemAnn R x : Set R) ⊆ Ring.zeroDivisors R :=
  fun _ hr ↦ ⟨x, hx, mem_elemAnn_iff.mp hr⟩

theorem biUnion_elemAnn_nonZeroZeroDivisors
    (hnd : (Ring.nonZeroZeroDivisors R).Nonempty) :
    (⋃ x ∈ Ring.nonZeroZeroDivisors R, (elemAnn R x : Set R)) = Ring.zeroDivisors R := by
  ext r
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_elemAnn_iff]
  constructor
  · rintro ⟨x, hx, hrx⟩
    exact ⟨x, hx.1, hrx⟩
  · intro hr
    rcases eq_or_ne r 0 with rfl | hr0
    · obtain ⟨x, hx⟩ := hnd
      exact ⟨x, hx, zero_mul x⟩
    · obtain ⟨s, hs0, hrs⟩ := Ring.mem_zeroDivisors_iff.mp hr
      have hs : s ∈ Ring.nonZeroZeroDivisors R :=
        ⟨hs0, r, hr0, mul_comm r s ▸ hrs⟩
      exact ⟨s, hs, hrs⟩

theorem setAnn_union (A B : Set R) : setAnn R (A ∪ B) = setAnn R A ⊓ setAnn R B := by
  ext r
  simp only [mem_setAnn_iff, Set.mem_union, Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun b hb ↦ h b (Or.inr hb)⟩,
    fun ⟨hA, hB⟩ x hx ↦ hx.elim (hA x) (hB x)⟩

theorem setAnn_sup_ideals (I J : Ideal R) :
    setAnn R ((I ⊔ J : Ideal R) : Set R) = setAnn R (I : Set R) ⊓ setAnn R (J : Set R) := by
  ext r
  simp only [mem_setAnn_iff, SetLike.mem_coe, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun a ha ↦ h a (Ideal.mem_sup_left ha), fun b hb ↦ h b (Ideal.mem_sup_right hb)⟩
  · rintro ⟨hI, hJ⟩ x hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [mul_add, hI a ha, hJ b hb, add_zero]

theorem mem_setAnn_sup_elemAnn_iff {x y c : R} :
    c ∈ setAnn R ((elemAnn R x ⊔ elemAnn R y : Ideal R) : Set R) ↔
      elemAnn R x ≤ elemAnn R c ∧ elemAnn R y ≤ elemAnn R c := by
  rw [setAnn_sup_ideals, Submodule.mem_inf, mem_setAnn_iff, mem_setAnn_iff]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨fun r hr ↦ mem_elemAnn_iff.mpr (mul_comm c r ▸ hx r hr),
      fun r hr ↦ mem_elemAnn_iff.mpr (mul_comm c r ▸ hy r hr)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨fun r hr ↦ mul_comm r c ▸ mem_elemAnn_iff.mp (hx hr),
      fun r hr ↦ mul_comm r c ▸ mem_elemAnn_iff.mp (hy hr)⟩

theorem moduleZeroDivisors_ideal_subset_zeroDivisors (I : Ideal R) :
    moduleZeroDivisors R I ⊆ Ring.zeroDivisors R := by
  rintro r ⟨a, _, ha0, hra⟩
  exact ⟨a, ha0, hra⟩

@[simp]
theorem moduleZeroDivisors_top :
    moduleZeroDivisors R (⊤ : Ideal R) = Ring.zeroDivisors R := by
  ext r
  simp [Ring.mem_zeroDivisors_iff]

theorem moduleZeroDivisors_elemAnn_eq_zeroDivisors_iff {x : R}
    (hx : x ∈ Ring.nonZeroZeroDivisors R) :
    moduleZeroDivisors R (elemAnn R x) = Ring.zeroDivisors R ↔
      ∀ y ∈ Ring.nonZeroZeroDivisors R, elemAnn R x ⊓ elemAnn R y ≠ ⊥ := by
  have hxZ : elemAnn R x ≠ ⊥ := elemAnn_ne_bot_iff_mem_zeroDivisors.mpr hx.2
  obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hxZ
  constructor
  · intro h y hy
    have hy' : y ∈ moduleZeroDivisors R (elemAnn R x) := h.symm ▸ hy.2
    obtain ⟨a, ha, ha0, hya⟩ := mem_moduleZeroDivisors_ideal_iff.mp hy'
    intro hbot
    apply ha0
    have hamem : a ∈ elemAnn R x ⊓ elemAnn R y :=
      ⟨ha, mem_elemAnn_iff.mpr (mul_comm y a ▸ hya)⟩
    rwa [hbot, Submodule.mem_bot] at hamem
  · intro h
    apply Set.Subset.antisymm (moduleZeroDivisors_ideal_subset_zeroDivisors _)
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨a₀, ha₀, ha₀0, zero_mul a₀⟩
    · obtain ⟨a, ⟨hax, hay⟩, ha0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (h y ⟨hy0, hy⟩)
      have hya : y * a = 0 := by
        rw [mul_comm]
        exact mem_elemAnn_iff.mp hay
      exact ⟨a, hax, ha0, hya⟩

theorem elemAnn_prod_mk {A B : Type*} [CommSemiring A] [CommSemiring B] (a : A) (b : B) :
    elemAnn (A × B) (a, b) = (elemAnn A a).prod (elemAnn B b) := by
  ext ⟨r, s⟩; simp [Prod.ext_iff, Ideal.mem_prod]

theorem map_elemAnn {S : Type*} [CommSemiring S] (e : R ≃+* S) (x : R) :
    (elemAnn R x).map (e : R →+* S) = elemAnn S (e x) := by
  ext s
  rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective, mem_elemAnn_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    change e r * e x = 0
    rw [← map_mul, mem_elemAnn_iff.mp hr, map_zero]
  · intro hs
    refine ⟨e.symm s, mem_elemAnn_iff.mpr ?_, e.apply_symm_apply s⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply, hs, map_zero]

theorem map_setAnn {S : Type*} [CommSemiring S] (e : R ≃+* S) (A : Set R) :
    (setAnn R A).map (e : R →+* S) = setAnn S (e '' A) := by
  ext s
  rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective, mem_setAnn_iff,
    Set.forall_mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩ a ha
    change e r * e a = 0
    rw [← map_mul, mem_setAnn_iff.mp hr a ha, map_zero]
  · intro hs
    refine ⟨e.symm s, mem_setAnn_iff.mpr fun a ha ↦ ?_, e.apply_symm_apply s⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply, hs ha, map_zero]

end Annihilators

/-! ### 2. Inclusion Graph of Annihilators, Annihilator Graph, and Ideal Families -/

section Graphs

variable (R : Type*) [CommSemiring R]

/-- The inclusion graph of annihilators $\Gamma'(R)$ of a commutative semiring $R$: vertices are
nonzero zero divisors $Z(R)^* = \mathrm{Ring.nonZeroZeroDivisors}\; R$, and distinct vertices
$x, y$ are adjacent iff $\mathrm{ann}_R(x) \subseteq \mathrm{ann}_R(y)$ or
$\mathrm{ann}_R(y) \subseteq \mathrm{ann}_R(x)$. -/
def inclusionAnnGraph : SimpleGraph (Ring.nonZeroZeroDivisors R) where
  Adj x y := x ≠ y ∧ (elemAnn R x.1 ≤ elemAnn R y.1 ∨ elemAnn R y.1 ≤ elemAnn R x.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `inclusionAnnGraph`. -/
theorem inclusionAnnGraph_def (x y : Ring.nonZeroZeroDivisors R) :
    (inclusionAnnGraph R).Adj x y =
      (x ≠ y ∧ (elemAnn R x.1 ≤ elemAnn R y.1 ∨ elemAnn R y.1 ≤ elemAnn R x.1)) := by rfl

/-- Badawi's annihilator graph $AG(R)$ of a commutative semiring $R$: vertices are nonzero zero
divisors $Z(R)^*$, and distinct vertices $x, y$ are adjacent iff
$\mathrm{ann}_R(x y) \neq \mathrm{ann}_R(x) \cup \mathrm{ann}_R(y)$. -/
def annihilatorGraph : SimpleGraph (Ring.nonZeroZeroDivisors R) where
  Adj x y :=
    x ≠ y ∧ (elemAnn R (x.1 * y.1) : Set R) ≠ (elemAnn R x.1 : Set R) ∪ (elemAnn R y.1 : Set R)
  symm := ⟨fun x y ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [mul_comm y.1 x.1, Set.union_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `annihilatorGraph`. -/
theorem annihilatorGraph_def (x y : Ring.nonZeroZeroDivisors R) :
    (annihilatorGraph R).Adj x y =
      (x ≠ y ∧
        (elemAnn R (x.1 * y.1) : Set R) ≠ (elemAnn R x.1 : Set R) ∪ (elemAnn R y.1 : Set R)) := by
  rfl

/-- The family $\Sigma = \{\mathrm{ann}_R(x) \mid x \in Z(R)^*\}$ of point annihilators of
nonzero zero divisors of $R$. -/
def annihilatorIdealSet : Set (Ideal R) := elemAnn R '' Ring.nonZeroZeroDivisors R

/-- Definitional unfolding of `annihilatorIdealSet`. -/
theorem annihilatorIdealSet_def :
    annihilatorIdealSet R = elemAnn R '' Ring.nonZeroZeroDivisors R := by rfl

/-- The set $\mathrm{Ass}(R) = \{\mathfrak{p} \subseteq R \mid \mathfrak{p}\text{ prime and }
\exists x \in R,\; \mathfrak{p} = \mathrm{ann}_R(x)\}$ of prime ideals of $R$ that are point
annihilators. Over Noetherian rings this coincides with `associatedPrimes R R`. -/
def pointAssociatedPrimes : Set (Ideal R) := {P : Ideal R | P.IsPrime ∧ ∃ x : R, P = elemAnn R x}

/-- Definitional unfolding of `pointAssociatedPrimes`. -/
theorem pointAssociatedPrimes_def :
    pointAssociatedPrimes R = {P : Ideal R | P.IsPrime ∧ ∃ x : R, P = elemAnn R x} := by rfl

/-- The set $\mathrm{Max}(R)$ of maximal ideals of $R$. -/
def maximalIdeals : Set (Ideal R) := {M : Ideal R | M.IsMaximal}

/-- Definitional unfolding of `maximalIdeals`. -/
theorem maximalIdeals_def : maximalIdeals R = {M : Ideal R | M.IsMaximal} := by rfl

variable {R}

@[simp, grind =] theorem inclusionAnnGraph_adj {x y : Ring.nonZeroZeroDivisors R} :
    (inclusionAnnGraph R).Adj x y ↔
      x ≠ y ∧ (elemAnn R x.1 ≤ elemAnn R y.1 ∨ elemAnn R y.1 ≤ elemAnn R x.1) := by rfl

theorem inclusionAnnGraph_adj_iff_val_ne {x y : Ring.nonZeroZeroDivisors R} :
    (inclusionAnnGraph R).Adj x y ↔
      x.1 ≠ y.1 ∧ (elemAnn R x.1 ≤ elemAnn R y.1 ∨ elemAnn R y.1 ≤ elemAnn R x.1) := by
  rw [inclusionAnnGraph_adj, ne_eq, Subtype.ext_iff]

@[simp, grind =] theorem annihilatorGraph_adj {x y : Ring.nonZeroZeroDivisors R} :
    (annihilatorGraph R).Adj x y ↔
      x ≠ y ∧
        (elemAnn R (x.1 * y.1) : Set R) ≠ (elemAnn R x.1 : Set R) ∪ (elemAnn R y.1 : Set R) := by
  rfl

theorem annihilatorGraph_adj_iff_val_ne {x y : Ring.nonZeroZeroDivisors R} :
    (annihilatorGraph R).Adj x y ↔
      x.1 ≠ y.1 ∧
        (elemAnn R (x.1 * y.1) : Set R) ≠ (elemAnn R x.1 : Set R) ∪ (elemAnn R y.1 : Set R) := by
  rw [annihilatorGraph_adj, ne_eq, Subtype.ext_iff]

theorem compl_annihilatorGraph_adj {x y : Ring.nonZeroZeroDivisors R} :
    (annihilatorGraph R)ᶜ.Adj x y ↔
      x ≠ y ∧
        (elemAnn R (x.1 * y.1) : Set R) = (elemAnn R x.1 : Set R) ∪ (elemAnn R y.1 : Set R) := by
  rw [SimpleGraph.compl_adj, annihilatorGraph_adj]; tauto

@[simp, grind =] theorem mem_annihilatorIdealSet_iff {I : Ideal R} :
    I ∈ annihilatorIdealSet R ↔ ∃ x ∈ Ring.nonZeroZeroDivisors R, elemAnn R x = I := by rfl

@[simp, grind =] theorem mem_pointAssociatedPrimes_iff {P : Ideal R} :
    P ∈ pointAssociatedPrimes R ↔ P.IsPrime ∧ ∃ x : R, P = elemAnn R x := by rfl

@[simp, grind =] theorem mem_maximalIdeals_iff {M : Ideal R} :
    M ∈ maximalIdeals R ↔ M.IsMaximal := by rfl

theorem pointAssociatedPrimes_eq_associatedPrimes [IsNoetherianRing R] :
    pointAssociatedPrimes R = associatedPrimes R R := by
  ext P
  rw [mem_pointAssociatedPrimes_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  simp [elemAnn_def]

theorem pointAssociatedPrimes_subset_annihilatorIdealSet
    (hnd : (Ring.nonZeroZeroDivisors R).Nonempty) :
    pointAssociatedPrimes R ⊆ annihilatorIdealSet R := by
  rintro P ⟨hP, x, rfl⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hP.ne_top elemAnn_zero
  have hxZ : x ∈ Ring.zeroDivisors R := by
    rw [← elemAnn_ne_bot_iff_mem_zeroDivisors]
    intro hbot
    obtain ⟨u, hu0, v, hv0, huv⟩ := hnd
    have hmem : u * v ∈ (⊥ : Ideal R) := by simp [huv]
    rw [← hbot] at hmem
    rcases hP.mem_or_mem hmem with hu | hv
    · rw [hbot, Submodule.mem_bot] at hu
      exact hu0 hu
    · rw [hbot, Submodule.mem_bot] at hv
      exact hv0 hv
  exact ⟨x, ⟨hx0, hxZ⟩, rfl⟩

theorem setAnn_zeroDivisors_eq_sInf_annihilatorIdealSet
    (hnd : (Ring.nonZeroZeroDivisors R).Nonempty) :
    setAnn R (Ring.zeroDivisors R) = sInf (annihilatorIdealSet R) := by
  obtain ⟨_, _⟩ := hnd
  ext r
  simp only [mem_setAnn_iff, Ideal.mem_sInf, mem_annihilatorIdealSet_iff]
  constructor
  · rintro hr _ ⟨x, hx, rfl⟩
    exact mem_elemAnn_iff.mpr (hr x hx.2)
  · intro hr z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact mul_zero r
    · exact mem_elemAnn_iff.mp (hr ⟨z, ⟨hz0, hz⟩, rfl⟩)

/-- A ring isomorphism `e : R ≃+* S` induces an isomorphism of inclusion graphs of annihilators
$\Gamma'(R) \simeq_g \Gamma'(S)$. -/
def inclusionAnnGraphIso {S : Type*} [CommSemiring S] (e : R ≃+* S) :
    inclusionAnnGraph R ≃g inclusionAnnGraph S where
  toFun x := ⟨e x.1, e.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr x.2⟩
  invFun y := ⟨e.symm y.1, e.symm.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    change (inclusionAnnGraph S).Adj ⟨e x.1, _⟩ ⟨e y.1, _⟩ ↔ _
    rw [inclusionAnnGraph_adj_iff_val_ne, inclusionAnnGraph_adj_iff_val_ne,
      e.injective.ne_iff, ← map_elemAnn e x.1, ← map_elemAnn e y.1]
    have hle : ∀ I J : Ideal R,
        I.map (e : R →+* S) ≤ J.map (e : R →+* S) ↔ I ≤ J := fun I J ↦
      ⟨fun h r hr ↦ by
        obtain ⟨r', hr', heq⟩ :=
          (Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective).mp
            (h (Ideal.mem_map_of_mem _ hr))
        exact e.injective heq ▸ hr',
        Ideal.map_mono⟩
    rw [hle, hle]

@[simp] theorem inclusionAnnGraphIso_apply {S : Type*} [CommSemiring S] (e : R ≃+* S)
    (x : Ring.nonZeroZeroDivisors R) : (inclusionAnnGraphIso e x).1 = e x.1 := by rfl

@[simp] theorem inclusionAnnGraphIso_symm_apply {S : Type*} [CommSemiring S] (e : R ≃+* S)
    (y : Ring.nonZeroZeroDivisors S) : ((inclusionAnnGraphIso e).symm y).1 = e.symm y.1 := by rfl

/-- A ring isomorphism `e : R ≃+* S` induces an isomorphism of annihilator graphs
$AG(R) \simeq_g AG(S)$. -/
def annihilatorGraphIso {S : Type*} [CommSemiring S] (e : R ≃+* S) :
    annihilatorGraph R ≃g annihilatorGraph S where
  toFun x := ⟨e x.1, e.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr x.2⟩
  invFun y := ⟨e.symm y.1, e.symm.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    change (annihilatorGraph S).Adj ⟨e x.1, _⟩ ⟨e y.1, _⟩ ↔ _
    rw [annihilatorGraph_adj_iff_val_ne, annihilatorGraph_adj_iff_val_ne,
      e.injective.ne_iff, ← map_mul, ← map_elemAnn e (x.1 * y.1), ← map_elemAnn e x.1,
      ← map_elemAnn e y.1]
    have himg : ∀ I : Ideal R,
        ((I.map (e : R →+* S) : Ideal S) : Set S) = (e : R →+* S) '' (I : Set R) := fun I ↦ by
      ext s; simp [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective]
    have heinj : Function.Injective (e : R →+* S) := e.injective
    rw [himg, himg, himg, ← Set.image_union, (Set.image_injective.mpr heinj).ne_iff]

@[simp] theorem annihilatorGraphIso_apply {S : Type*} [CommSemiring S] (e : R ≃+* S)
    (x : Ring.nonZeroZeroDivisors R) : (annihilatorGraphIso e x).1 = e x.1 := by rfl

/-- A ring isomorphism `e : R ≃+* S` induces an isomorphism of complemented annihilator graphs
$\overline{AG(R)} \simeq_g \overline{AG(S)}$. -/
def complAnnihilatorGraphIso {S : Type*} [CommSemiring S] (e : R ≃+* S) :
    (annihilatorGraph R)ᶜ ≃g (annihilatorGraph S)ᶜ where
  toEquiv := (annihilatorGraphIso e).toEquiv
  map_rel_iff' {x y} := by
    simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv]
    rw [(annihilatorGraphIso e).injective.ne_iff, (annihilatorGraphIso e).map_rel_iff]

end Graphs

/-! ### 3. Shared Commutative-Algebraic Lemmas -/

section CommRingHelpers

variable {R : Type*} [CommRing R]

theorem elemAnn_neg (x : R) : elemAnn R (-x) = elemAnn R x := by ext r; simp

/-- Two-ideal union avoidance: an ideal contained in the set-theoretic union of two ideals is
contained in one of them. -/
theorem ideal_le_or_le_of_subset_union {I J K : Ideal R}
    (h : (I : Set R) ⊆ (J : Set R) ∪ (K : Set R)) : I ≤ J ∨ I ≤ K := by
  by_contra! hnot
  obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hnot.1
  obtain ⟨b, hbI, hbK⟩ := Set.not_subset.mp hnot.2
  have haK : a ∈ K := (h haI).resolve_left haJ
  have hbJ : b ∈ J := (h hbI).resolve_right hbK
  rcases h (I.add_mem haI hbI) with habJ | habK
  · exact haJ ((add_sub_cancel_right a b) ▸ J.sub_mem habJ hbJ)
  · exact hbK ((add_sub_cancel_left a b) ▸ K.sub_mem habK haK)

/-- Huckaba's theorem (`[Huckaba, Theorem 2.1]`): every minimal prime ideal of a commutative ring
is contained in `Ring.zeroDivisors R`. -/
theorem minimalPrime_subset_zeroDivisors {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    (p : Set R) ⊆ Ring.zeroDivisors R := fun _ hx ↦
  Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors.mpr
    (notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hx hp)

/-- In any reduced commutative ring, `Ring.zeroDivisors R` equals the union of all minimal prime
ideals (`[Huckaba, Corollary 2.4]`). -/
theorem iUnion_minimalPrimes_eq_zeroDivisors [IsReduced R] :
    (⋃ p ∈ minimalPrimes R, (p : Set R)) = Ring.zeroDivisors R := by
  have hrad : (⊥ : Ideal R).radical = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨n, hn⟩
    rw [Submodule.mem_bot] at hn ⊢
    exact IsNilpotent.eq_zero ⟨n, hn⟩
  ext x
  have hu := Set.ext_iff.mp (Ideal.iUnion_minimalPrimes (I := (⊥ : Ideal R))) x
  simpa [minimalPrimes, hrad, Ring.mem_zeroDivisors_iff] using hu

/-- Huckaba's annihilator witness lemma (`[Huckaba, Corollary 2.2]`): in a reduced commutative
ring, for every minimal prime $\mathfrak{p} \in \mathrm{Min}(R)$ and every $x \in \mathfrak{p}$,
there exists $a \in \mathrm{ann}_R(x)$ with $a \notin \mathfrak{p}$. -/
theorem exists_mem_elemAnn_notMem_of_mem_minimalPrimes [IsReduced R] {p : Ideal R}
    (hp : p ∈ minimalPrimes R) {x : R} (hx : x ∈ p) :
    ∃ a ∈ elemAnn R x, a ∉ p := by
  have := hp.isPrime
  have hrad :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime p) p
      (⊥ : Ideal R) hp
  have hxmap : algebraMap R (Localization.AtPrime p) x ∈
      ((⊥ : Ideal R).map (algebraMap R (Localization.AtPrime p))).radical := by
    rw [hrad]
    exact Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_bot] at hxmap
  obtain ⟨n, hn⟩ := hxmap
  rw [Submodule.mem_bot, ← map_pow, IsLocalization.map_eq_zero_iff p.primeCompl] at hn
  obtain ⟨⟨s, hs⟩, hsn⟩ := hn
  have hsx : (s * x) ^ (n + 1) = 0 := by
    calc
      (s * x) ^ (n + 1) = s ^ n * (s * x ^ n) * x := by ring
      _ = 0 := by rw [hsn]; ring
  have hsx0 : s * x = 0 := IsNilpotent.eq_zero ⟨n + 1, hsx⟩
  exact ⟨s, mem_elemAnn_iff.mpr hsx0, hs⟩

/-- Ganesan's theorem: if a commutative ring has at least one nonzero zero divisor and finitely
many zero divisors, then the entire ring is finite. -/
theorem finite_of_finite_zeroDivisors (hnd : (Ring.nonZeroZeroDivisors R).Nonempty)
    (hfin : (Ring.zeroDivisors R).Finite) : Finite R := by
  obtain ⟨x, hx0, hxZ⟩ := hnd
  have hK : Finite (elemAnn R x) := hfin.subset (coe_elemAnn_subset_zeroDivisors hx0)
  have hIm : Finite {y : R | ∃ r : R, r * x = y} :=
    hfin.subset (by rintro _ ⟨r, rfl⟩; exact Ring.mul_mem_zeroDivisors_left r hxZ)
  let rep : {y : R | ∃ r : R, r * x = y} → R := fun y ↦ y.2.choose
  have hrep : ∀ y : {y : R | ∃ r : R, r * x = y}, rep y * x = y.1 := fun y ↦ y.2.choose_spec
  let encode : R → {y : R | ∃ r : R, r * x = y} × elemAnn R x := fun r ↦
    let y : {y : R | ∃ r : R, r * x = y} := ⟨r * x, r, rfl⟩
    (y, ⟨r - rep y, mem_elemAnn_iff.mpr (by rw [sub_mul, hrep y, sub_self])⟩)
  have hinj : Function.Injective encode := by
    intro r₁ r₂ heq
    have hy : (encode r₁).1 = (encode r₂).1 := congrArg Prod.fst heq
    have hk : ((encode r₁).2 : R) = ((encode r₂).2 : R) :=
      congrArg (fun p ↦ (p.2 : R)) heq
    dsimp [encode] at hy hk
    rw [hy] at hk
    exact sub_left_injective hk
  exact Finite.of_injective encode hinj

/-- A nontrivial commutative ring that is not indecomposable splits as a product of two nontrivial
commutative rings in the same universe. -/
theorem exists_prod_of_not_isIndecomposableRing {A : Type u} [CommRing A] [Nontrivial A]
    (h : ¬ IsIndecomposableRing A) :
    ∃ (R₁ R₂ : Type u) (_ : CommRing R₁) (_ : CommRing R₂) (_ : Nontrivial R₁)
      (_ : Nontrivial R₂), Nonempty (A ≃+* R₁ × R₂) := by
  have hA : Nontrivial A := inferInstance
  rw [CommSemiring.isIndecomposableRing_iff] at h
  push Not at h
  obtain ⟨e, he, he0, he1⟩ := h hA
  have hee : e * e = e := he.eq
  have h1ee : (1 - e) * (1 - e) = 1 - e := by
    calc
      (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
      _ = 1 - e := by rw [hee]; ring
  have he1e : e * (1 - e) = 0 := by
    calc
      e * (1 - e) = e - e * e := by ring
      _ = 0 := by rw [hee, sub_self]
  let I : Ideal A := Ideal.span {1 - e}
  let J : Ideal A := Ideal.span {e}
  have hI_ne_top : I ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    rintro ⟨a, ha⟩
    apply he0
    calc
      e = 1 * e := (one_mul e).symm
      _ = a * (1 - e) * e := by rw [ha]
      _ = a * (e * (1 - e)) := by ring
      _ = 0 := by rw [he1e, mul_zero]
  have hJ_ne_top : J ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    rintro ⟨b, hb⟩
    apply he1
    symm
    apply sub_eq_zero.mp
    calc
      1 - e = 1 * (1 - e) := (one_mul _).symm
      _ = b * e * (1 - e) := by rw [hb]
      _ = b * (e * (1 - e)) := by ring
      _ = 0 := by rw [he1e, mul_zero]
  have hntI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have hntJ : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  let φ : A →+* (A ⧸ I) × (A ⧸ J) := RingHom.prod (Ideal.Quotient.mk I) (Ideal.Quotient.mk J)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxI : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hx)
    have hxJ : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hx)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hxI
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxJ
    calc
      a * (1 - e) = a * ((1 - e) * (1 - e)) := by rw [h1ee]
      _ = (a * (1 - e)) * (1 - e) := by ring
      _ = (b * e) * (1 - e) := by rw [hb]
      _ = b * (e * (1 - e)) := by ring
      _ = 0 := by rw [he1e, mul_zero]
  have hsurj : Function.Surjective φ := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    refine ⟨x₁ * e + x₂ * (1 - e), Prod.ext ?_ ?_⟩
    · apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton']
      refine ⟨x₂ - x₁, ?_⟩
      ring
    · apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton']
      refine ⟨x₁ - x₂, ?_⟩
      ring
  exact ⟨A ⧸ I, A ⧸ J, inferInstance, inferInstance, hntI, hntJ,
    ⟨RingEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩⟩

/-- Classification of commutative rings whose nonzero zero-divisor set is a singleton $\{a\}$
with $a^2 = 0$: $R$ is isomorphic either to $\mathbb{Z}_4$ or to $\mathbb{Z}_2[X] / (X^2)$. -/
theorem equiv_zmod4_or_quotientSpanXSq_of_nonZeroZeroDivisors_eq_singleton {a : R}
    (hZ : Ring.nonZeroZeroDivisors R = {a}) (ha2 : a ^ 2 = 0) :
    Nonempty (R ≃+* ZMod 4) ∨
      Nonempty (R ≃+* (ZMod 2)[X] ⧸ Ideal.span ({X ^ 2} : Set (ZMod 2)[X])) := by
  have ha_mem : a ∈ Ring.nonZeroZeroDivisors R := by simp [hZ]
  have ha0 : a ≠ 0 := ha_mem.1
  have hnt : Nontrivial R := ⟨⟨a, 0, ha0⟩⟩
  have hZR : Ring.zeroDivisors R = {0, a} := by
    rw [Ring.zeroDivisors_eq_insert_zero, hZ]
  have hann_eq : (elemAnn R a : Set R) = {0, a} := by
    apply Set.Subset.antisymm (hZR ▸ coe_elemAnn_subset_zeroDivisors ha0)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxa
    · exact Submodule.zero_mem _
    · rw [Set.mem_singleton_iff.mp hxa]
      exact mem_elemAnn_iff.mpr (sq a ▸ ha2)
  have ha_in_ann : a ∈ elemAnn R a := mem_elemAnn_iff.mpr (sq a ▸ ha2)
  have h2a : (2 : R) * a = 0 := by
    have hmem : a + a ∈ ({0, a} : Set R) := hann_eq ▸ Ideal.add_mem _ ha_in_ann ha_in_ann
    rcases Set.mem_insert_iff.mp hmem with h0 | haa
    · simpa [two_mul] using h0
    · exfalso
      exact ha0 (add_left_cancel ((Set.mem_singleton_iff.mp haa).trans (add_zero a).symm))
  have h2_mem : (2 : R) ∈ ({0, a} : Set R) := hann_eq ▸ mem_elemAnn_iff.mpr h2a
  have hmul_mem : ∀ r : R, r * a = 0 ∨ r * a = a := fun r ↦ by
    simpa [hZR] using Ring.mul_mem_zeroDivisors_left r ha_mem.2
  have huniv : (Set.univ : Set R) = {0, 1, a, 1 + a} := by
    ext r
    simp only [Set.mem_univ, true_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hmul_mem r with hra0 | hraa
    · have hr : r ∈ ({0, a} : Set R) := hann_eq ▸ mem_elemAnn_iff.mpr hra0
      rcases Set.mem_insert_iff.mp hr with rfl | hxa
      · left; rfl
      · right; right; left; exact Set.mem_singleton_iff.mp hxa
    · have hr1 : r - 1 ∈ ({0, a} : Set R) :=
        hann_eq ▸ mem_elemAnn_iff.mpr (by rw [sub_mul, one_mul, hraa, sub_self])
      rcases Set.mem_insert_iff.mp hr1 with h0 | ha'
      · right; left; exact sub_eq_zero.mp h0
      · right; right; right; exact eq_add_of_sub_eq' (Set.mem_singleton_iff.mp ha')
  have h1a_ne0 : (1 : R) + a ≠ 0 := fun h ↦ by
    have h1 : (1 : R) = -a := eq_neg_of_add_eq_zero_left h
    have h1_mem : (1 : R) ∈ elemAnn R a := by
      rw [mem_elemAnn_iff, h1, neg_mul, ← sq, ha2, neg_zero]
    exact ha0 (elemAnn_eq_top_iff.mp (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one))
  rcases Set.mem_insert_iff.mp h2_mem with h20 | h2a_eq
  · right
    have hchar2 : CharP R 2 := ⟨fun n ↦ by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hdiv : (n : R) = ((n % 2 : ℕ) : R) := by
        conv_lhs => rw [← Nat.div_add_mod n 2]
        push_cast; rw [h20, zero_mul, zero_add]
      rw [hdiv]
      rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
      · simp [hm0]
      · simp [hm1, one_ne_zero]⟩
    let c2 : ZMod 2 →+* R := ZMod.castHom (dvd_refl 2) R
    let ev : (ZMod 2)[X] →+* R := Polynomial.eval₂RingHom c2 a
    have hker : ∀ p ∈ Ideal.span ({X ^ 2} : Set (ZMod 2)[X]), ev p = 0 := fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp [ev, ha2]
    let qHom : ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2} : Set (ZMod 2)[X])) →+* R :=
      Ideal.Quotient.lift _ ev hker
    let dHom : DualNumber (ZMod 2) →+* R :=
      qHom.comp (PaperLib.DualNumber.quotientSpanXSqRingEquiv (ZMod 2)).symm.toRingHom
    have hd_inl : ∀ x : ZMod 2, dHom (TrivSqZeroExt.inl x) = c2 x := fun x ↦ by
      simp [dHom, qHom, ev, PaperLib.DualNumber.quotientSpanXSqRingEquiv_symm_inl]
    have hd_eps : dHom DualNumber.eps = a := by
      simp [dHom, qHom, ev, PaperLib.DualNumber.quotientSpanXSqRingEquiv_symm_eps]
    have hd_eval : ∀ w : DualNumber (ZMod 2), dHom w = c2 w.fst + c2 w.snd * a := fun w ↦ by
      conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq w, DualNumber.inr_eq_smul_eps,
        ← TrivSqZeroExt.inl_mul_eq_smul]
      rw [map_add, map_mul, hd_inl, hd_inl, hd_eps]
    have hsurj : Function.Surjective dHom := fun r ↦ by
      rcases (huniv ▸ Set.mem_univ r : r ∈ ({0, 1, a, 1 + a} : Set R)) with rfl | rfl | rfl | rfl
      · exact ⟨0, map_zero dHom⟩
      · exact ⟨1, map_one dHom⟩
      · exact ⟨DualNumber.eps, hd_eps⟩
      · exact ⟨1 + DualNumber.eps, by rw [map_add, map_one, hd_eps]⟩
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun ⟨k, hk⟩ ↦ by
      interval_cases k
      · left; rfl
      · right; rfl
    have hinj : Function.Injective dHom := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      rw [hd_eval w] at hw
      rcases hz2 w.fst with hfz | hfz <;> rcases hz2 w.snd with hsz | hsz
      · exact TrivSqZeroExt.ext hfz hsz
      · rw [hfz, hsz, map_zero, map_one, zero_add, one_mul] at hw
        exact absurd hw ha0
      · rw [hfz, hsz, map_one, map_zero, zero_mul, add_zero] at hw
        exact absurd hw one_ne_zero
      · rw [hfz, hsz, map_one, one_mul] at hw
        exact absurd hw h1a_ne0
    let eDN : DualNumber (ZMod 2) ≃+* R := RingEquiv.ofBijective dHom ⟨hinj, hsurj⟩
    exact ⟨eDN.symm.trans (PaperLib.DualNumber.quotientSpanXSqRingEquiv (ZMod 2)).symm⟩
  · left
    have h2eq : (2 : R) = a := Set.mem_singleton_iff.mp h2a_eq
    have h40 : (4 : R) = 0 := by
      calc
        (4 : R) = (2 : R) * 2 := by norm_num
        _ = a * 2 := by rw [h2eq]
        _ = 0 := by rw [mul_comm, h2a]
    have hchar4 : CharP R 4 := ⟨fun n ↦ by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hdiv : (n : R) = ((n % 4 : ℕ) : R) := by
        conv_lhs => rw [← Nat.div_add_mod n 4]
        push_cast
        rw [h40, zero_mul, zero_add]
      rw [hdiv]
      have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
      interval_cases hm : n % 4
      · simp
      · simp [one_ne_zero]
      · simp [h2eq, ha0]
      · have h3 : (3 : R) = 1 + a := by
          rw [show (3 : R) = 1 + 2 by norm_num, h2eq]
        simp [h3, h1a_ne0]⟩
    let g : ZMod 4 →+* R := ZMod.castHom (dvd_refl 4) R
    have hg2 : g 2 = a := by
      have : g ((2 : ℕ) : ZMod 4) = ((2 : ℕ) : R) := map_natCast g 2
      simpa using this.trans (by simpa using h2eq)
    have hg3 : g 3 = 1 + a := by
      have : (3 : ZMod 4) = 1 + 2 := rfl
      rw [this, map_add, map_one, hg2]
    have hsurj : Function.Surjective g := by
      intro r
      rcases (huniv ▸ Set.mem_univ r : r ∈ ({0, 1, a, 1 + a} : Set R)) with rfl | rfl | rfl | rfl
      · exact ⟨0, map_zero g⟩
      · exact ⟨1, map_one g⟩
      · exact ⟨2, hg2⟩
      · exact ⟨3, hg3⟩
    have hinj : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨k, hk⟩ hd
      interval_cases k
      · rfl
      · change g 1 = 0 at hd; rw [map_one] at hd; exact absurd hd one_ne_zero
      · change g 2 = 0 at hd; rw [hg2] at hd; exact absurd hd ha0
      · change g 3 = 0 at hd; rw [hg3] at hd; exact absurd hd h1a_ne0
    exact ⟨(RingEquiv.ofBijective g ⟨hinj, hsurj⟩).symm⟩

end CommRingHelpers

end Papers.arxiv_2606_15498
