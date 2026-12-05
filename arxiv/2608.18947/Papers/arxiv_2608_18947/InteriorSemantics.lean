module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliel Minatti Andrade and Rogério Augusto
   dos Santos Fajardo, "Translations between interior preorder structures and coherent
   neighbourhood systems for intuitionist modal logic", arXiv:2608.18947 (v1),
   https://arxiv.org/abs/2608.18947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2608_18947.Syntax
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Zorn

/-!
# Interior Heyting Algebras and Interior Preorder Semantics

This module formalizes Section 3 of Andrade and Fajardo (`arXiv:2608.18947v1`), developing the
Heyting algebra of upsets `μ(X)` on a preordered set `(X, ≤)`, interior operators on Heyting
algebras, interior Heyting algebras, positive interior operators and interior preorder frames, the
recursive upset valuation and worldwise forcing semantics for the intuitionistic modal language,
and full soundness and strong canonical-frame completeness of the `iS4h` calculus in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2608.18947».Upset`: the complete Heyting algebra `μ(X)` of upward-closed subsets
  of a preordered set `X` ordered by forward set inclusion (`OrderDual (UpperSet X)`), with set
  bridge `Upset.toSet` / `Upset.ofSet`, explicit relative pseudocomplement `Upset.toSet_himp`
  (`Upset.mem_toSet_himp_iff`), and pseudocomplement formula `Upset.mem_toSet_compl_iff`.
* `Papers.«arxiv-2608.18947».IsInteriorOperator` and
  `Papers.«arxiv-2608.18947».InteriorHeytingAlgebra`: interior operators `(I_1)`–`(I_4)` on a
  Heyting algebra and bundled interior Heyting algebras, together with `monotone_of_map_inf`
  showing that meet preservation `(I_3)` alone implies monotonicity.
* `Papers.«arxiv-2608.18947».IsPositiveInteriorOperator` and
  `Papers.«arxiv-2608.18947».InteriorPreorderFrame`: positive interior operators on `Upset X` and
  bundled interior preorder frames `(X, ≤, i)`, instantiated on the non-Boolean, non-identity
  three-element chain benchmark `fin3InteriorFrame` / `fin3InteriorHeytingAlgebra`.
* `Papers.«arxiv-2608.18947».evalInterior`, `Papers.«arxiv-2608.18947».ForcesInterior`,
  `Papers.«arxiv-2608.18947».ForcesSetInterior`, `Papers.«arxiv-2608.18947».ValidOnInteriorFrame`,
  and `Papers.«arxiv-2608.18947».InteriorEntails`: recursive upset valuation, worldwise forcing
  `M, x ⊩ A`, frame validity, and `i`-semantic consequence `Γ ⊩_i A`.
* `Papers.«arxiv-2608.18947».soundness_interior`: soundness `Derivable Γ A → InteriorEntails Γ A`
  over arbitrary propositional variable types.
* `Papers.«arxiv-2608.18947».IsPrimeTheory`, `Papers.«arxiv-2608.18947».PrimeTheory`,
  `Papers.«arxiv-2608.18947».exists_primeTheory_extension`,
  `Papers.«arxiv-2608.18947».canonicalInteriorFrame`, and
  `Papers.«arxiv-2608.18947».evalInterior_canonicalValuation`: prime `iS4h` theories, the Zorn
  prime extension lemma, the canonical interior preorder frame, and the canonical truth lemma.
* `Papers.«arxiv-2608.18947».completeness_interior` and
  `Papers.«arxiv-2608.18947».derivable_iff_interiorEntails`: strong completeness
  `InteriorEntails Γ A → Derivable Γ A` and the soundness-and-completeness equivalence
  `Derivable Γ A ↔ InteriorEntails Γ A`, specialized unconditionally on `Formula ℕ` in
  `derivable_iff_interiorEntails_nat`, together with semantic counterexamples
  `interiorEntails_axiomA2_and_not_rightAssocDerivable_nat`,
  `interiorEntails_and_not_literalDerivable_nat`, and
  `interiorEntails_bot_imp_and_not_literalDerivable_nat` against `RightAssocDerivable` and
  `LiteralDerivable`.

## Source correspondence

* Section 3 (`heyting.tex`, lines 92–165):
  * Definitions 3.1–3.2 (`heyting.tex`, lines 95–101): `Preorder`, `Upset`, `Upset.toSet`,
    `Upset.ofSet`, `Upset.isUpperSet_toSet`
  * Proposition 3.3 (`heyting.tex`, lines 103–105): `HeytingAlgebra (Upset X)`, `Upset.toSet_himp`,
    `Upset.mem_toSet_himp_iff`, `Upset.mem_toSet_compl_iff`
  * Remark 3.4 (`\label{obs:pseudocomplement}`, `heyting.tex`, lines 108–112):
    `Upset.himp_eq_top_of_le`, `Upset.toSet_himp_eq_univ_of_subset`, `Upset.inf_himp_le`,
    `Upset.inter_toSet_himp_subset`
  * Definition 3.5 (`\label{Def 3.5}`, `heyting.tex`, lines 114–125): `IsInteriorOperator`,
    `InteriorHeytingAlgebra`
  * Remark 3.6 (`heyting.tex`, lines 127–129): `monotone_of_map_inf`, `IsInteriorOperator.monotone`
  * Definition 3.7 (`heyting.tex`, lines 131–133): `IsPositiveInteriorOperator`,
    `InteriorPreorderFrame`, `InteriorPreorderFrame.toInteriorHeytingAlgebra`
  * Definition 3.8 (`\label{Def 6.2.7}`, `heyting.tex`, lines 134–145): `evalInterior`,
    `toSet_evalInterior_var`, `toSet_evalInterior_bot`, `toSet_evalInterior_and`,
    `toSet_evalInterior_or`, `toSet_evalInterior_imp`, `toSet_evalInterior_box`
  * Definition 3.9 (`\label{Def 6.2.8}`, `heyting.tex`, lines 146–150): `ForcesInterior`,
    `ForcesSetInterior`, `ValidOnInteriorFrame`, `InteriorEntails`
  * Theorem 3.10 (`\label{Teo 6.2.9}`, `heyting.tex`, lines 152–154):
    `ForcesInterior.of_derivable`, `soundness_interior`
  * Theorem 3.11 (`\label{Teo 6.2.10}`, `heyting.tex`, lines 159–163): `completeness_interior`,
    `derivable_iff_interiorEntails`, `derivable_iff_interiorEntails_nat`
-/

@[expose] public section

namespace Papers.arxiv_2608_18947

universe u v w

/-! ### Heyting Algebra of Upsets on a Preorder -/

/-- The collection `μ(X)` of upward-closed subsets (upsets) of a preordered set `X`, ordered by
forward inclusion `⊆` (`OrderDual (UpperSet X)`), forming a complete lattice and Heyting algebra
with `⊥ = ∅`, `⊤ = Set.univ`, `⊓ = ∩`, and `⊔ = ∪`. -/
abbrev Upset (X : Type u) [Preorder X] : Type u :=
  OrderDual (UpperSet X)

namespace Upset

section Preorder

variable {X : Type u} [Preorder X]

/-- Underlying upward-closed subset of `X` associated to an element of `Upset X`. -/
def toSet (a : Upset X) : Set X :=
  (OrderDual.ofDual a : UpperSet X)

/-- Unfolding equation for `Upset.toSet`. -/
theorem toSet_def (a : Upset X) : a.toSet = (OrderDual.ofDual a : UpperSet X) :=
  rfl

/-- Constructor building an element of `Upset X` from a subset `s : Set X` and an `IsUpperSet s`
proof. -/
def ofSet (s : Set X) (hs : IsUpperSet s) : Upset X :=
  OrderDual.toDual ⟨s, hs⟩

/-- Unfolding equation for `Upset.ofSet`. -/
theorem ofSet_def (s : Set X) (hs : IsUpperSet s) :
    ofSet s hs = OrderDual.toDual ⟨s, hs⟩ :=
  rfl

/-- The underlying set of any `a : Upset X` is upward closed with respect to `≤`. -/
theorem isUpperSet_toSet (a : Upset X) : IsUpperSet a.toSet :=
  (OrderDual.ofDual a).upper

/-- Membership in `a.toSet` is upward persistent along the preorder on `X`. -/
theorem mem_toSet_of_le (a : Upset X) {x y : X} (hxy : x ≤ y) (hx : x ∈ a.toSet) :
    y ∈ a.toSet :=
  a.isUpperSet_toSet hxy hx

/-- `Upset.toSet` is injective. -/
theorem toSet_injective : Function.Injective (toSet (X := X)) :=
  fun _ _ h => OrderDual.ofDual.injective (UpperSet.ext h)

/-- Extensionality for `Upset X`: two upsets are equal when they have the same elements. -/
@[ext]
theorem ext {a b : Upset X} (h : ∀ x : X, x ∈ a.toSet ↔ x ∈ b.toSet) : a = b :=
  toSet_injective (Set.ext h)

/-- Equality of underlying sets characterizes equality in `Upset X`. -/
@[simp, grind =]
theorem toSet_inj {a b : Upset X} : a.toSet = b.toSet ↔ a = b :=
  toSet_injective.eq_iff

/-- Underlying set of an upset constructed via `Upset.ofSet`. -/
@[simp, grind =]
theorem toSet_ofSet (s : Set X) (hs : IsUpperSet s) : (ofSet s hs).toSet = s :=
  rfl

/-- Rebuilding an upset from its underlying set recovers the original upset. -/
@[simp, grind =]
theorem ofSet_toSet (a : Upset X) (hs : IsUpperSet a.toSet) :
    ofSet a.toSet hs = a := by
  ext x
  simp

/-- The partial order on `Upset X` coincides with subset inclusion on underlying sets. -/
theorem le_iff_subset {a b : Upset X} : a ≤ b ↔ a.toSet ⊆ b.toSet :=
  Iff.rfl

/-- Underlying set of the bottom upset `⊥` is `∅`. -/
@[simp, grind =]
theorem toSet_bot : (⊥ : Upset X).toSet = ∅ :=
  rfl

/-- Underlying set of the top upset `⊤` is `Set.univ`. -/
@[simp, grind =]
theorem toSet_top : (⊤ : Upset X).toSet = Set.univ :=
  rfl

/-- Underlying set of the binary meet `a ⊓ b` in `Upset X` is `a.toSet ∩ b.toSet`. -/
@[simp, grind =]
theorem toSet_inf (a b : Upset X) : (a ⊓ b).toSet = a.toSet ∩ b.toSet :=
  rfl

/-- Underlying set of the binary join `a ⊔ b` in `Upset X` is the union `a.toSet ∪ b.toSet`. -/
@[simp, grind =]
theorem toSet_sup (a b : Upset X) : (a ⊔ b).toSet = a.toSet ∪ b.toSet :=
  rfl

/-- Underlying set of the supremum `sSup S` in `Upset X` is the union of the underlying sets. -/
@[simp, grind =]
theorem toSet_sSup (S : Set (Upset X)) : (sSup S).toSet = ⋃ u ∈ S, u.toSet := by
  ext x
  simp [toSet]

/-- Underlying set of the infimum `sInf S` in `Upset X` is the intersection of the underlying
sets. -/
@[simp, grind =]
theorem toSet_sInf (S : Set (Upset X)) : (sInf S).toSet = ⋂ u ∈ S, u.toSet := by
  ext x
  simp [toSet]

/-- An upset equals `⊤` if and only if its underlying set is `Set.univ`. -/
theorem eq_top_iff_toSet_eq_univ {a : Upset X} : a = ⊤ ↔ a.toSet = Set.univ := by
  rw [← toSet_inj, toSet_top]

/-- An upset equals `⊥` if and only if its underlying set is `∅`. -/
theorem eq_bot_iff_toSet_eq_empty {a : Upset X} : a = ⊥ ↔ a.toSet = ∅ := by
  rw [← toSet_inj, toSet_bot]

/-- Pointwise membership formula for Heyting implication `a ⇨ b` in `Upset X`: `x ∈ (a ⇨ b).toSet`
holds iff every `y ≥ x` belonging to `a.toSet` also belongs to `b.toSet`. -/
@[simp, grind =]
theorem mem_toSet_himp_iff {a b : Upset X} {x : X} :
    x ∈ (a ⇨ b).toSet ↔ ∀ y : X, x ≤ y → y ∈ a.toSet → y ∈ b.toSet := by
  let w : Upset X := ofSet {z : X | x ≤ z} (fun _ _ h₁ h₂ => le_trans h₂ h₁)
  refine ⟨fun hx y hxy hya => ?_, fun h => ?_⟩
  · have hw : w ≤ a ⇨ b := le_iff_subset.mpr fun z hz => (a ⇨ b).isUpperSet_toSet hz hx
    exact (le_iff_subset.mp (le_himp_iff.mp hw)) ⟨hxy, hya⟩
  · have hw : w ≤ a ⇨ b := le_himp_iff.mpr (le_iff_subset.mpr fun y hy => h y hy.1 hy.2)
    exact le_iff_subset.mp hw le_rfl

/-- Explicit set-level formula for the relative pseudocomplement `a ⇨ b` in the Heyting algebra of
upsets `Upset X`. -/
theorem toSet_himp (a b : Upset X) :
    (a ⇨ b).toSet = {x : X | ∀ y : X, x ≤ y → y ∈ a.toSet → y ∈ b.toSet} :=
  Set.ext fun _ => mem_toSet_himp_iff

/-- Pointwise membership formula for the pseudocomplement `aᶜ` in `Upset X`: `x ∈ aᶜ.toSet` holds
iff no `y ≥ x` belongs to `a.toSet`. -/
@[simp, grind =]
theorem mem_toSet_compl_iff {a : Upset X} {x : X} :
    x ∈ aᶜ.toSet ↔ ∀ y : X, x ≤ y → y ∉ a.toSet := by
  rw [← himp_bot, mem_toSet_himp_iff]
  simp

/-- Explicit set-level formula for the pseudocomplement `aᶜ` in `Upset X`. -/
theorem toSet_compl (a : Upset X) :
    aᶜ.toSet = {x : X | ∀ y : X, x ≤ y → y ∉ a.toSet} :=
  Set.ext fun _ => mem_toSet_compl_iff

/-- Whenever `a ≤ b` in `Upset X`, their relative pseudocomplement `a ⇨ b` equals `⊤`. -/
theorem himp_eq_top_of_le {a b : Upset X} (h : a ≤ b) : a ⇨ b = ⊤ :=
  himp_eq_top_iff.mpr h

/-- Set-level form of `Upset.himp_eq_top_of_le`: if `a.toSet ⊆ b.toSet`, then
`(a ⇨ b).toSet = Set.univ`. -/
theorem toSet_himp_eq_univ_of_subset {a b : Upset X} (h : a.toSet ⊆ b.toSet) :
    (a ⇨ b).toSet = Set.univ := by
  rw [himp_eq_top_of_le (le_iff_subset.mpr h), toSet_top]

/-- Modus ponens inequality `a ⊓ (a ⇨ b) ≤ b` in the Heyting algebra of upsets `Upset X`. -/
theorem inf_himp_le (a b : Upset X) : a ⊓ (a ⇨ b) ≤ b :=
  _root_.inf_himp_le

/-- Set-level modus ponens inclusion `a.toSet ∩ (a ⇨ b).toSet ⊆ b.toSet` for upsets, following from
reflexivity of `≤`. -/
theorem inter_toSet_himp_subset (a b : Upset X) :
    a.toSet ∩ (a ⇨ b).toSet ⊆ b.toSet := by
  rw [← toSet_inf]
  exact le_iff_subset.mp (inf_himp_le a b)

end Preorder

end Upset

/-! ### Interior Operators, Interior Heyting Algebras, and Interior Preorder Frames -/

/-- An operator `i : H → H` on a Heyting algebra `H` is an interior operator when it satisfies
deflation `(I_1): i a ≤ a`, co-idempotence `(I_2): i a ≤ i (i a)`, binary meet preservation
`(I_3): i (a ⊓ b) = i a ⊓ i b`, and top preservation `(I_4): i ⊤ = ⊤`. -/
def IsInteriorOperator {H : Type u} [HeytingAlgebra H] (i : H → H) : Prop :=
  (∀ a, i a ≤ a) ∧ (∀ a, i a ≤ i (i a)) ∧ (∀ a b, i (a ⊓ b) = i a ⊓ i b) ∧ i ⊤ = ⊤

/-- Unfolding equation for `IsInteriorOperator`. -/
theorem isInteriorOperator_def {H : Type u} [HeytingAlgebra H] (i : H → H) :
    IsInteriorOperator i =
      ((∀ a, i a ≤ a) ∧ (∀ a, i a ≤ i (i a)) ∧ (∀ a b, i (a ⊓ b) = i a ⊓ i b) ∧ i ⊤ = ⊤) :=
  rfl

/-- Equivalence characterization of `IsInteriorOperator`. -/
theorem isInteriorOperator_iff {H : Type u} [HeytingAlgebra H] {i : H → H} :
    IsInteriorOperator i ↔
      (∀ a, i a ≤ a) ∧ (∀ a, i a ≤ i (i a)) ∧ (∀ a b, i (a ⊓ b) = i a ⊓ i b) ∧ i ⊤ = ⊤ :=
  Iff.rfl

/-- Any map on a meet-semilattice preserving binary meets (`i (a ⊓ b) = i a ⊓ i b`) is monotone. -/
theorem monotone_of_map_inf {H : Type u} [SemilatticeInf H] {i : H → H}
      (hI3 : ∀ a b, i (a ⊓ b) = i a ⊓ i b) : Monotone i := by
  intro a b hab
  have hEq : a ⊓ b = a := inf_eq_left.mpr hab
  have hiEq : i a = i a ⊓ i b := by rw [← hI3, hEq]
  exact inf_eq_left.mp hiEq.symm

namespace IsInteriorOperator

section HeytingAlgebra

variable {H : Type u} [HeytingAlgebra H] {i : H → H}

/-- Axiom `(I_1)`: an interior operator is deflationary (`i a ≤ a`). -/
theorem le_self (hi : IsInteriorOperator i) (a : H) : i a ≤ a :=
  hi.1 a

/-- Axiom `(I_2)`: an interior operator satisfies `i a ≤ i (i a)`. -/
theorem le_idem (hi : IsInteriorOperator i) (a : H) : i a ≤ i (i a) :=
  hi.2.1 a

/-- Axiom `(I_3)`: an interior operator preserves binary meets. -/
theorem map_inf (hi : IsInteriorOperator i) (a b : H) : i (a ⊓ b) = i a ⊓ i b :=
  hi.2.2.1 a b

/-- Axiom `(I_4)`: an interior operator preserves the top element `⊤`. -/
theorem map_top (hi : IsInteriorOperator i) : i ⊤ = ⊤ :=
  hi.2.2.2

/-- Idempotence `i (i a) = i a` of an interior operator, combining `(I_1)` at `i a` with `(I_2)`. -/
theorem idem (hi : IsInteriorOperator i) (a : H) : i (i a) = i a :=
  le_antisymm (hi.le_self (i a)) (hi.le_idem a)

/-- Every interior operator on a Heyting algebra is monotone. -/
theorem monotone (hi : IsInteriorOperator i) : Monotone i :=
  monotone_of_map_inf hi.map_inf

/-- Sub-multiplicativity of an interior operator with respect to Heyting implication (`K` law). -/
theorem map_himp_le (hi : IsInteriorOperator i) (a b : H) : i (a ⇨ b) ≤ i a ⇨ i b := by
  rw [le_himp_iff, ← hi.map_inf]
  exact hi.monotone himp_inf_le

end HeytingAlgebra

end IsInteriorOperator

/-- The identity map on any Heyting algebra is an interior operator. -/
theorem isInteriorOperator_id (H : Type u) [HeytingAlgebra H] :
    IsInteriorOperator (fun a : H => a) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl, rfl⟩

/-- Bundled interior Heyting algebra `(H, i)`, equipping a Heyting algebra `H` with an interior
operator `interiorOp : H → H` satisfying `(I_1)`–`(I_4)`. -/
@[ext]
structure InteriorHeytingAlgebra (H : Type u) [HeytingAlgebra H] : Type u where
  /-- Interior operator `i : H → H` of the interior Heyting algebra. -/
  interiorOp : H → H
  /-- Proof that `interiorOp` satisfies the interior operator axioms `(I_1)`–`(I_4)`. -/
  isInterior : IsInteriorOperator interiorOp

namespace InteriorHeytingAlgebra

variable {H : Type u} [HeytingAlgebra H]

variable (H) in
/-- Trivial interior Heyting algebra structure with the identity interior operator. -/
def id : InteriorHeytingAlgebra H where
  interiorOp a := a
  isInterior := isInteriorOperator_id H

/-- `InteriorHeytingAlgebra H` is inhabited by `InteriorHeytingAlgebra.id H`. -/
instance : Inhabited (InteriorHeytingAlgebra H) :=
  ⟨id H⟩

/-- Deflation `(I_1)` for `A.interiorOp`. -/
theorem le_self (A : InteriorHeytingAlgebra H) (a : H) : A.interiorOp a ≤ a :=
  A.isInterior.le_self a

/-- Co-idempotence `(I_2)` for `A.interiorOp`. -/
theorem le_idem (A : InteriorHeytingAlgebra H) (a : H) :
    A.interiorOp a ≤ A.interiorOp (A.interiorOp a) :=
  A.isInterior.le_idem a

/-- Binary meet preservation `(I_3)` for `A.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_inf (A : InteriorHeytingAlgebra H) (a b : H) :
    A.interiorOp (a ⊓ b) = A.interiorOp a ⊓ A.interiorOp b :=
  A.isInterior.map_inf a b

/-- Top preservation `(I_4)` for `A.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_top (A : InteriorHeytingAlgebra H) : A.interiorOp ⊤ = ⊤ :=
  A.isInterior.map_top

/-- Idempotence `i (i a) = i a` for `A.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_idem (A : InteriorHeytingAlgebra H) (a : H) :
    A.interiorOp (A.interiorOp a) = A.interiorOp a :=
  A.isInterior.idem a

/-- Monotonicity of `A.interiorOp`. -/
theorem monotone (A : InteriorHeytingAlgebra H) : Monotone A.interiorOp :=
  A.isInterior.monotone

/-- Heyting implication distribution inequality `i (a ⇨ b) ≤ i a ⇨ i b` for `A.interiorOp`. -/
theorem interiorOp_himp_le (A : InteriorHeytingAlgebra H) (a b : H) :
    A.interiorOp (a ⇨ b) ≤ A.interiorOp a ⇨ A.interiorOp b :=
  A.isInterior.map_himp_le a b

end InteriorHeytingAlgebra

/-- A positive interior operator on a preordered set `X` is an interior operator on the Heyting
algebra `Upset X` of upsets of `X`. -/
def IsPositiveInteriorOperator {X : Type u} [Preorder X] (i : Upset X → Upset X) : Prop :=
  IsInteriorOperator i

/-- Unfolding equation for `IsPositiveInteriorOperator`. -/
theorem isPositiveInteriorOperator_def {X : Type u} [Preorder X] (i : Upset X → Upset X) :
    IsPositiveInteriorOperator i = IsInteriorOperator i :=
  rfl

/-- Equivalence characterization of `IsPositiveInteriorOperator`. -/
@[simp, grind =]
theorem isPositiveInteriorOperator_iff {X : Type u} [Preorder X] {i : Upset X → Upset X} :
    IsPositiveInteriorOperator i ↔ IsInteriorOperator i :=
  Iff.rfl

/-- An interior preorder frame `(X, ≤, i)` is a preordered set `X` equipped with a positive interior
operator `interiorOp : Upset X → Upset X`. -/
@[ext]
structure InteriorPreorderFrame (X : Type u) [Preorder X] : Type u where
  /-- Positive interior operator `i : μ(X) → μ(X)` on the Heyting algebra of upsets. -/
  interiorOp : Upset X → Upset X
  /-- Proof that `interiorOp` satisfies `(I_1)`–`(I_4)` on `Upset X`. -/
  isInterior : IsPositiveInteriorOperator interiorOp

namespace InteriorPreorderFrame

variable {X : Type u} [Preorder X]

/-- Underlying `InteriorHeytingAlgebra (Upset X)` of an `InteriorPreorderFrame X`. -/
def toInteriorHeytingAlgebra (F : InteriorPreorderFrame X) : InteriorHeytingAlgebra (Upset X) where
  interiorOp := F.interiorOp
  isInterior := F.isInterior

/-- `toInteriorHeytingAlgebra` preserves `interiorOp` definitionally. -/
@[simp, grind =]
theorem toInteriorHeytingAlgebra_interiorOp (F : InteriorPreorderFrame X) :
    F.toInteriorHeytingAlgebra.interiorOp = F.interiorOp :=
  rfl

variable (X) in
/-- Identity interior preorder frame on a preordered set `X`. -/
def id : InteriorPreorderFrame X where
  interiorOp u := u
  isInterior := isInteriorOperator_id (Upset X)

/-- `InteriorPreorderFrame X` is inhabited by `InteriorPreorderFrame.id X`. -/
instance : Inhabited (InteriorPreorderFrame X) :=
  ⟨id X⟩

/-- Deflation `(I_1)` for `F.interiorOp`. -/
theorem le_self (F : InteriorPreorderFrame X) (u : Upset X) : F.interiorOp u ≤ u :=
  F.isInterior.le_self u

/-- Co-idempotence `(I_2)` for `F.interiorOp`. -/
theorem le_idem (F : InteriorPreorderFrame X) (u : Upset X) :
    F.interiorOp u ≤ F.interiorOp (F.interiorOp u) :=
  F.isInterior.le_idem u

/-- Binary meet preservation `(I_3)` for `F.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_inf (F : InteriorPreorderFrame X) (u v : Upset X) :
    F.interiorOp (u ⊓ v) = F.interiorOp u ⊓ F.interiorOp v :=
  F.isInterior.map_inf u v

/-- Top preservation `(I_4)` for `F.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_top (F : InteriorPreorderFrame X) : F.interiorOp ⊤ = ⊤ :=
  F.isInterior.map_top

/-- Idempotence `i (i u) = i u` for `F.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_idem (F : InteriorPreorderFrame X) (u : Upset X) :
    F.interiorOp (F.interiorOp u) = F.interiorOp u :=
  F.isInterior.idem u

/-- Monotonicity of `F.interiorOp`. -/
theorem monotone (F : InteriorPreorderFrame X) : Monotone F.interiorOp :=
  F.isInterior.monotone

/-- Modal distribution inequality `i (u ⇨ v) ≤ i u ⇨ i v` for `F.interiorOp`. -/
theorem interiorOp_himp_le (F : InteriorPreorderFrame X) (u v : Upset X) :
    F.interiorOp (u ⇨ v) ≤ F.interiorOp u ⇨ F.interiorOp v :=
  F.isInterior.map_himp_le u v

end InteriorPreorderFrame

/-! ### Non-Boolean, Non-Identity Benchmark Instance on `Fin 3` -/

/-- Proper nonempty upset `{1, 2}` of the three-element linear chain `Fin 3` (`0 ≤ 1 ≤ 2`). -/
def fin3MidUpset : Upset (Fin 3) :=
  Upset.ofSet {x : Fin 3 | (1 : Fin 3) ≤ x} (fun _ _ h₁ h₂ => le_trans h₂ h₁)

/-- Membership in `fin3MidUpset.toSet` holds iff `1 ≤ x`. -/
@[simp, grind =]
theorem mem_toSet_fin3MidUpset_iff (x : Fin 3) :
    x ∈ fin3MidUpset.toSet ↔ (1 : Fin 3) ≤ x :=
  Iff.rfl

/-- `fin3MidUpset` is nonempty (`≠ ⊥`). -/
theorem fin3MidUpset_ne_bot : fin3MidUpset ≠ ⊥ := by
  intro h
  have h1 : (1 : Fin 3) ∈ fin3MidUpset.toSet := by simp
  rw [h, Upset.toSet_bot] at h1
  exact h1

/-- `fin3MidUpset` is a proper upset (`≠ ⊤`). -/
theorem fin3MidUpset_ne_top : fin3MidUpset ≠ ⊤ := by
  intro h
  have h0 : (0 : Fin 3) ∈ fin3MidUpset.toSet := by
    rw [h, Upset.toSet_top]
    trivial
  simp at h0

/-- `Upset (Fin 3)` is genuinely non-Boolean: excluded middle fails for `fin3MidUpset`, since
`(fin3MidUpset ⊔ fin3MidUpsetᶜ).toSet = {1, 2} ≠ Set.univ`. -/
theorem fin3MidUpset_sup_compl_ne_top : fin3MidUpset ⊔ fin3MidUpsetᶜ ≠ ⊤ := by
  intro h
  have h0 : (0 : Fin 3) ∈ (fin3MidUpset ⊔ fin3MidUpsetᶜ).toSet := by
    rw [h, Upset.toSet_top]
    trivial
  rw [Upset.toSet_sup, Set.mem_union, Upset.mem_toSet_compl_iff] at h0
  rcases h0 with h0Mid | h0Compl
  · simp at h0Mid
  · exact h0Compl 1 (Fin.zero_le 1) (by simp)

/-- Global-truth interior operator on `Upset (Fin 3)`, sending `⊤` (`Set.univ`) to `⊤` and every
proper upset to `⊥` (`∅`). -/
noncomputable def fin3GlobalInteriorOp (u : Upset (Fin 3)) : Upset (Fin 3) :=
  @ite _ (u = ⊤) (Classical.propDecidable (u = ⊤)) ⊤ ⊥

private theorem fin3GlobalInteriorOp_of_eq_top {u : Upset (Fin 3)} (hu : u = ⊤) :
    fin3GlobalInteriorOp u = ⊤ := by
  unfold fin3GlobalInteriorOp
  split_ifs
  rfl

private theorem fin3GlobalInteriorOp_of_ne_top {u : Upset (Fin 3)} (hu : u ≠ ⊤) :
    fin3GlobalInteriorOp u = ⊥ := by
  unfold fin3GlobalInteriorOp
  split_ifs with h
  · exact False.elim (hu h)
  · rfl

/-- `fin3GlobalInteriorOp` satisfies the positive interior operator axioms `(I_1)`–`(I_4)`. -/
theorem isPositiveInteriorOperator_fin3GlobalInteriorOp :
    IsPositiveInteriorOperator fin3GlobalInteriorOp := by
  refine ⟨?_, ?_, ?_, fin3GlobalInteriorOp_of_eq_top rfl⟩
  · intro a
    by_cases ha : a = ⊤
    · rw [fin3GlobalInteriorOp_of_eq_top ha, ha]
    · rw [fin3GlobalInteriorOp_of_ne_top ha]
      exact bot_le
  · intro a
    by_cases ha : a = ⊤
    · rw [fin3GlobalInteriorOp_of_eq_top ha, fin3GlobalInteriorOp_of_eq_top rfl]
    · rw [fin3GlobalInteriorOp_of_ne_top ha]
      exact bot_le
  · intro a b
    by_cases hab : a ⊓ b = ⊤
    · rcases inf_eq_top_iff.mp hab with ⟨ha, hb⟩
      rw [fin3GlobalInteriorOp_of_eq_top hab, fin3GlobalInteriorOp_of_eq_top ha,
        fin3GlobalInteriorOp_of_eq_top hb, top_inf_eq]
    · rw [fin3GlobalInteriorOp_of_ne_top hab]
      by_cases ha : a = ⊤
      · have hb : b ≠ ⊤ := fun hb => hab (inf_eq_top_iff.mpr ⟨ha, hb⟩)
        rw [fin3GlobalInteriorOp_of_eq_top ha, fin3GlobalInteriorOp_of_ne_top hb, top_inf_eq]
      · rw [fin3GlobalInteriorOp_of_ne_top ha, bot_inf_eq]

/-- Concrete non-Boolean, non-identity `InteriorPreorderFrame` on `Fin 3`. -/
noncomputable def fin3InteriorFrame : InteriorPreorderFrame (Fin 3) where
  interiorOp := fin3GlobalInteriorOp
  isInterior := by exact isPositiveInteriorOperator_fin3GlobalInteriorOp

/-- Concrete non-Boolean, non-identity `InteriorHeytingAlgebra` on `Upset (Fin 3)`. -/
noncomputable def fin3InteriorHeytingAlgebra : InteriorHeytingAlgebra (Upset (Fin 3)) :=
  fin3InteriorFrame.toInteriorHeytingAlgebra

/-- On `fin3InteriorFrame`, the proper nonempty upset `fin3MidUpset` (`{1, 2}`) has empty interior
`⊥ ≠ fin3MidUpset`, witnessing that the interior operator is strictly non-identity. -/
theorem fin3InteriorFrame_apply_mid :
    fin3InteriorFrame.interiorOp fin3MidUpset = ⊥ ∧
      fin3InteriorFrame.interiorOp fin3MidUpset ≠ fin3MidUpset := by
  have hEq : fin3InteriorFrame.interiorOp fin3MidUpset = ⊥ :=
    fin3GlobalInteriorOp_of_ne_top fin3MidUpset_ne_top
  exact ⟨hEq, hEq ▸ fin3MidUpset_ne_bot.symm⟩

/-! ### Interior Preorder Valuation, Forcing, and `i`-Semantic Consequence -/

/-- Recursive extension `V : Formula P → Upset X` of a propositional upset valuation
`v : P → Upset X` on an interior preorder frame `F : InteriorPreorderFrame X`. -/
def evalInterior {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) : Formula P → Upset X
  | .var p => v p
  | .bot => ⊥
  | .or A B => evalInterior F v A ⊔ evalInterior F v B
  | .and A B => evalInterior F v A ⊓ evalInterior F v B
  | .imp A B => evalInterior F v A ⇨ evalInterior F v B
  | .box A => F.interiorOp (evalInterior F v A)

/-- Structural unfolding equation for `evalInterior` across all formula constructors. -/
theorem evalInterior_def {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (A : Formula P) :
    evalInterior F v A =
      match A with
      | .var p => v p
      | .bot => ⊥
      | .or B C => evalInterior F v B ⊔ evalInterior F v C
      | .and B C => evalInterior F v B ⊓ evalInterior F v C
      | .imp B C => evalInterior F v B ⇨ evalInterior F v C
      | .box B => F.interiorOp (evalInterior F v B) := by
  cases A <;> rfl

/-- `evalInterior` on a propositional variable returns its assigned upset. -/
@[simp, grind =]
theorem evalInterior_var {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (p : P) :
    evalInterior F v (.var p) = v p :=
  rfl

/-- `evalInterior` maps `⊥` to the bottom upset `⊥`. -/
@[simp, grind =]
theorem evalInterior_bot {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) :
    evalInterior F v (.bot : Formula P) = ⊥ :=
  rfl

/-- `evalInterior` maps disjunction `A ∨ B` to join `⊔` in `Upset X`. -/
@[simp, grind =]
theorem evalInterior_or {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (A B : Formula P) :
    evalInterior F v (A.or B) = evalInterior F v A ⊔ evalInterior F v B :=
  rfl

/-- `evalInterior` maps conjunction `A ∧ B` to meet `⊓` in `Upset X`. -/
@[simp, grind =]
theorem evalInterior_and {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (A B : Formula P) :
    evalInterior F v (A.and B) = evalInterior F v A ⊓ evalInterior F v B :=
  rfl

/-- `evalInterior` maps implication `A → B` to Heyting implication `⇨` in `Upset X`. -/
@[simp, grind =]
theorem evalInterior_imp {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (A B : Formula P) :
    evalInterior F v (A.imp B) = evalInterior F v A ⇨ evalInterior F v B :=
  rfl

/-- `evalInterior` maps `□A` to `F.interiorOp (evalInterior F v A)`. -/
@[simp, grind =]
theorem evalInterior_box {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (A : Formula P) :
    evalInterior F v A.box = F.interiorOp (evalInterior F v A) :=
  rfl

/-- `evalInterior` maps derived `⊤` (`⊥ → ⊥`) to `⊤ : Upset X`. -/
@[simp, grind =]
theorem evalInterior_top {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) :
    evalInterior F v (Formula.top : Formula P) = ⊤ := by
  simp [Formula.top_def]

/-- `evalInterior` maps derived negation `¬A` to the pseudocomplement `(evalInterior F v A)ᶜ`. -/
@[simp, grind =]
theorem evalInterior_neg {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (A : Formula P) :
    evalInterior F v A.neg = (evalInterior F v A)ᶜ := by
  simp [Formula.neg_def]

/-- `evalInterior` maps derived bi-implication `A ↔ B` to the meet of the two Heyting
implications. -/
@[simp, grind =]
theorem evalInterior_iff {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (A B : Formula P) :
    evalInterior F v (A.iff B) =
      (evalInterior F v A ⇨ evalInterior F v B) ⊓ (evalInterior F v B ⇨ evalInterior F v A) := by
  simp [Formula.iff_def]

/-- Set-level equation for `evalInterior` on a propositional variable. -/
theorem toSet_evalInterior_var {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (p : P) :
    (evalInterior F v (.var p)).toSet = (v p).toSet :=
  rfl

/-- Set-level equation for `evalInterior` on `⊥`: `V(⊥) = ∅`. -/
theorem toSet_evalInterior_bot {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) :
    (evalInterior F v (.bot : Formula P)).toSet = ∅ :=
  rfl

/-- Set-level equation for `evalInterior` on conjunction: `V(A ∧ B) = V(A) ∩ V(B)`. -/
theorem toSet_evalInterior_and {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (A B : Formula P) :
    (evalInterior F v (A.and B)).toSet =
      (evalInterior F v A).toSet ∩ (evalInterior F v B).toSet :=
  rfl

/-- Set-level equation for `evalInterior` on disjunction: `V(A ∨ B) = V(A) ∪ V(B)`. -/
theorem toSet_evalInterior_or {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (A B : Formula P) :
    (evalInterior F v (A.or B)).toSet =
      (evalInterior F v A).toSet ∪ (evalInterior F v B).toSet :=
  rfl

/-- Set-level equation for `evalInterior` on implication: `V(A → B) = V(A) ⇨ V(B)`. -/
theorem toSet_evalInterior_imp {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (A B : Formula P) :
    (evalInterior F v (A.imp B)).toSet =
      (evalInterior F v A ⇨ evalInterior F v B).toSet :=
  rfl

/-- Set-level equation for `evalInterior` on `□A`: `V(□A) = i(V(A))`. -/
theorem toSet_evalInterior_box {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (A : Formula P) :
    (evalInterior F v A.box).toSet = (F.interiorOp (evalInterior F v A)).toSet :=
  rfl

/-- Semantic substitution lemma: evaluating `A.subst σ` under `v` coincides with evaluating `A`
under the pulled-back valuation `fun p => evalInterior F v (σ p)`. -/
theorem evalInterior_subst {P : Type u} {Q : Type v} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : Q → Upset X) (σ : P → Formula Q) (A : Formula P) :
    evalInterior F v (A.subst σ) = evalInterior F (fun p => evalInterior F v (σ p)) A := by
  induction A <;> simp_all

/-- Worldwise forcing `(F, v), x ⊩ A` on an interior preorder frame, defined by membership
`x ∈ (evalInterior F v A).toSet`. -/
def ForcesInterior {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (x : X) (A : Formula P) : Prop :=
  x ∈ (evalInterior F v A).toSet

/-- Unfolding equation for `ForcesInterior`. -/
theorem forcesInterior_def {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesInterior F v x A = (x ∈ (evalInterior F v A).toSet) :=
  rfl

/-- Equivalence characterization of `ForcesInterior`. -/
@[simp, grind =]
theorem forcesInterior_iff {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesInterior F v x A ↔ x ∈ (evalInterior F v A).toSet :=
  Iff.rfl

/-- Intuitionistic heredity (upward persistence) of worldwise forcing along `x ≤ y`. -/
theorem ForcesInterior.mono {P : Type u} {X : Type w} [Preorder X] {F : InteriorPreorderFrame X}
    {v : P → Upset X} {x y : X} {A : Formula P} (hxy : x ≤ y)
    (hx : ForcesInterior F v x A) : ForcesInterior F v y A :=
  (evalInterior F v A).mem_toSet_of_le hxy hx

/-- Worldwise forcing `(F, v), x ⊩ Γ` of a set of formulas `Γ`, holding when every `B ∈ Γ` is
forced at `x`. -/
def ForcesSetInterior {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (x : X) (Γ : Set (Formula P)) : Prop :=
  ∀ B ∈ Γ, ForcesInterior F v x B

/-- Unfolding equation for `ForcesSetInterior`. -/
theorem forcesSetInterior_def {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (v : P → Upset X) (x : X) (Γ : Set (Formula P)) :
    ForcesSetInterior F v x Γ = (∀ B ∈ Γ, ForcesInterior F v x B) :=
  rfl

/-- Equivalence characterization of `ForcesSetInterior`. -/
theorem forcesSetInterior_iff {P : Type u} {X : Type w} [Preorder X]
    {F : InteriorPreorderFrame X} {v : P → Upset X} {x : X} {Γ : Set (Formula P)} :
    ForcesSetInterior F v x Γ ↔ ∀ B ∈ Γ, ForcesInterior F v x B :=
  Iff.rfl

/-- The empty set of formulas is forced at every world. -/
@[simp]
theorem forcesSetInterior_empty {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X) :
    ForcesSetInterior F v x (∅ : Set (Formula P)) :=
  fun _ h => False.elim h

/-- Frame validity of a formula `A` on an interior preorder frame `F`, requiring
`evalInterior F v A = ⊤` for every valuation `v`. -/
def ValidOnInteriorFrame {P : Type u} {X : Type w} [Preorder X] (F : InteriorPreorderFrame X)
    (A : Formula P) : Prop :=
  ∀ v : P → Upset X, evalInterior F v A = ⊤

/-- Unfolding equation for `ValidOnInteriorFrame`. -/
theorem validOnInteriorFrame_def {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (A : Formula P) :
    ValidOnInteriorFrame F A = (∀ v : P → Upset X, evalInterior F v A = ⊤) :=
  rfl

/-- Equivalence characterization of `ValidOnInteriorFrame`. -/
theorem validOnInteriorFrame_iff {P : Type u} {X : Type w} [Preorder X]
    {F : InteriorPreorderFrame X} {A : Formula P} :
    ValidOnInteriorFrame F A ↔ ∀ v : P → Upset X, evalInterior F v A = ⊤ :=
  Iff.rfl

/-- A formula is valid on `F` if and only if it is forced at every world `x : X` under every
valuation `v`. -/
theorem validOnInteriorFrame_iff_forall_forcesInterior {P : Type u} {X : Type w} [Preorder X]
    {F : InteriorPreorderFrame X} {A : Formula P} :
    ValidOnInteriorFrame F A ↔ ∀ (v : P → Upset X) (x : X), ForcesInterior F v x A := by
  constructor
  · intro h v x
    rw [forcesInterior_iff, h v, Upset.toSet_top]
    trivial
  · intro h v
    ext x
    simp only [Upset.toSet_top, Set.mem_univ, iff_true]
    exact (forcesInterior_iff F v x A).mp (h v x)

/-- `i`-semantic consequence `Γ ⊩_i A`: for every preordered set `X`, interior preorder frame `F`
on `X`, valuation `v : P → Upset X`, and world `x : X`, forcing `Γ` at `x` implies forcing `A`
at `x`. -/
def InteriorEntails {P : Type u} (Γ : Set (Formula P)) (A : Formula P) : Prop :=
  ∀ (X : Type u) [Preorder X] (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X),
    ForcesSetInterior F v x Γ → ForcesInterior F v x A

/-- Unfolding equation for `InteriorEntails`. -/
theorem interiorEntails_def {P : Type u} (Γ : Set (Formula P)) (A : Formula P) :
    InteriorEntails Γ A =
      (∀ (X : Type u) [Preorder X] (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X),
        ForcesSetInterior F v x Γ → ForcesInterior F v x A) :=
  rfl

/-- Equivalence characterization of `InteriorEntails`. -/
theorem interiorEntails_iff {P : Type u} {Γ : Set (Formula P)} {A : Formula P} :
    InteriorEntails Γ A ↔
      ∀ (X : Type u) [Preorder X] (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X),
        ForcesSetInterior F v x Γ → ForcesInterior F v x A :=
  Iff.rfl

/-! ### Soundness of `iS4h` for Interior Preorder Semantics -/

/-- Every propositional `iS4h` axiom (`A_1`–`A_9`) is valid on every interior preorder frame. -/
theorem IsPropositionalAxiom.validOnInteriorFrame {P : Type u} {X : Type w} [Preorder X]
    {A : Formula P} (hAx : IsPropositionalAxiom A) (F : InteriorPreorderFrame X) :
    ValidOnInteriorFrame F A := by
  intro v
  rcases hAx with ⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q, r⟩ |
      ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p⟩
  · change evalInterior F v (.imp (.var p) (.imp (.var q) (.var p))) = ⊤
    simp
  · change evalInterior F v
      (.imp (.imp (.var p) (.imp (.var q) (.var r)))
        (.imp (.imp (.var p) (.var q)) (.imp (.var p) (.var r)))) = ⊤
    simp only [evalInterior_imp, evalInterior_var, himp_eq_top_iff]
    rw [le_himp_iff, le_himp_iff]
    calc
      ((v p ⇨ v q ⇨ v r) ⊓ (v p ⇨ v q)) ⊓ v p
          = (v p ⇨ v q ⇨ v r) ⊓ ((v p ⇨ v q) ⊓ v p) := inf_assoc _ _ _
      _ ≤ (v p ⇨ v q ⇨ v r) ⊓ (v q ⊓ v p) := by simp [himp_inf_self]
      _ = ((v p ⇨ v q ⇨ v r) ⊓ v p) ⊓ v q := by ac_rfl
      _ ≤ (v q ⇨ v r) ⊓ v q := inf_le_inf_right _ himp_inf_le
      _ ≤ v r := himp_inf_le
  · change evalInterior F v (.imp (.var p) (.or (.var p) (.var q))) = ⊤
    simp
  · change evalInterior F v (.imp (.var q) (.or (.var p) (.var q))) = ⊤
    simp
  · change evalInterior F v
      (.imp (.imp (.var p) (.var r))
        (.imp (.imp (.var q) (.var r)) (.imp (.or (.var p) (.var q)) (.var r)))) = ⊤
    simp only [evalInterior_imp, evalInterior_or, evalInterior_var, himp_eq_top_iff]
    rw [le_himp_iff, le_himp_comm, sup_le_iff]
    exact ⟨le_himp_comm.mp inf_le_left, le_himp_comm.mp inf_le_right⟩
  · change evalInterior F v (.imp (.and (.var p) (.var q)) (.var p)) = ⊤
    simp
  · change evalInterior F v (.imp (.and (.var p) (.var q)) (.var q)) = ⊤
    simp
  · change evalInterior F v
      (.imp (.imp (.var p) (.var q))
        (.imp (.imp (.var p) (.var r)) (.imp (.var p) (.and (.var q) (.var r))))) = ⊤
    simp only [evalInterior_imp, evalInterior_and, evalInterior_var, himp_eq_top_iff]
    rw [le_himp_iff, le_himp_iff, le_inf_iff]
    refine ⟨?_, ?_⟩
    · exact (inf_le_inf_right _ inf_le_left).trans himp_inf_le
    · exact (inf_le_inf_right _ inf_le_right).trans himp_inf_le
  · change evalInterior F v (.imp .bot (.var p)) = ⊤
    simp

/-- Every `iS4h` axiom (`A_1`–`A_9`, `K`, `T`, `4`) is valid on every interior preorder frame. -/
theorem IsIS4hAxiom.validOnInteriorFrame {P : Type u} {X : Type w} [Preorder X]
    {A : Formula P} (hAx : IsIS4hAxiom A) (F : InteriorPreorderFrame X) :
    ValidOnInteriorFrame F A := by
  rcases hAx with hProp | ⟨p, q⟩ | ⟨p⟩ | ⟨p⟩
  · exact hProp.validOnInteriorFrame F
  · intro v
    change evalInterior F v
      (.imp (.box (.imp (.var p) (.var q))) (.imp (.box (.var p)) (.box (.var q)))) = ⊤
    simp [F.interiorOp_himp_le]
  · intro v
    change evalInterior F v (.imp (.box (.var p)) (.var p)) = ⊤
    simp [F.le_self]
  · intro v
    change evalInterior F v (.imp (.box (.var p)) (.box (.box (.var p)))) = ⊤
    simp

/-- Universe-polymorphic local soundness of `Derivable`: if `Γ ⊢ A`, then every world `x : X` in
any interior preorder frame `F` forcing `Γ` under `v` also forces `A`. -/
theorem ForcesInterior.of_derivable {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) {Γ : Set (Formula P)} {A : Formula P} (hDer : Derivable Γ A)
    {v : P → Upset X} {x : X} (hΓ : ForcesSetInterior F v x Γ) :
    ForcesInterior F v x A := by
  induction hDer generalizing v x with
  | ax hAx =>
      exact validOnInteriorFrame_iff_forall_forcesInterior.mp (hAx.validOnInteriorFrame F) v x
  | hyp hMem =>
      exact hΓ _ hMem
  | mp _ _ ihImp ihA =>
      have hImpX := ihImp hΓ
      have hAX := ihA hΓ
      rw [forcesInterior_iff, evalInterior_imp, Upset.mem_toSet_himp_iff] at hImpX
      exact hImpX x le_rfl hAX
  | us σ _ ih =>
      rw [forcesInterior_iff, evalInterior_subst]
      exact ih (forcesSetInterior_empty F _ x)
  | gen _ ih =>
      have hTop : evalInterior F v _ = ⊤ :=
        validOnInteriorFrame_iff_forall_forcesInterior.mpr
          (fun v' y => ih (forcesSetInterior_empty F v' y)) v
      rw [forcesInterior_iff, evalInterior_box, hTop, F.interiorOp_top, Upset.toSet_top]
      trivial
  | of_empty _ ih =>
      exact ih (forcesSetInterior_empty F v x)

/-- Every theorem of `iS4h` evaluates to `⊤` under every valuation on every interior preorder
frame. -/
theorem IsTheorem.evalInterior_eq_top {P : Type u} {X : Type w} [Preorder X]
    {A : Formula P} (hThm : IsProvable A) (F : InteriorPreorderFrame X) (v : P → Upset X) :
    evalInterior F v A = ⊤ :=
  validOnInteriorFrame_iff_forall_forcesInterior.mpr
    (fun v' x => ForcesInterior.of_derivable F hThm (forcesSetInterior_empty F v' x)) v

/-- Soundness of the `iS4h` calculus with respect to `i`-semantic consequence: `Γ ⊢ A` implies
`Γ ⊩_i A`. -/
theorem soundness_interior {P : Type u} {Γ : Set (Formula P)} {A : Formula P}
    (hDer : Derivable Γ A) : InteriorEntails Γ A :=
  fun _ _ F _ _ hΓ => ForcesInterior.of_derivable F hDer hΓ

/-! ### Prime `iS4h` Theories, Canonical Interior Frame, and Strong Completeness -/

/-- A set of formulas `T` is a prime `iS4h` theory when it is deductively closed under `Derivable`,
consistent (`⊥ ∉ T`), and satisfies the disjunction property (`B ∨ C ∈ T → B ∈ T ∨ C ∈ T`). -/
def IsPrimeTheory {P : Type u} (T : Set (Formula P)) : Prop :=
  (∀ B, Derivable T B → B ∈ T) ∧ Formula.bot ∉ T ∧ (∀ B C, B.or C ∈ T → B ∈ T ∨ C ∈ T)

/-- Unfolding equation for `IsPrimeTheory`. -/
theorem isPrimeTheory_def {P : Type u} (T : Set (Formula P)) :
    IsPrimeTheory T =
      ((∀ B, Derivable T B → B ∈ T) ∧ Formula.bot ∉ T ∧ (∀ B C, B.or C ∈ T → B ∈ T ∨ C ∈ T)) :=
  rfl

/-- Equivalence characterization of `IsPrimeTheory`. -/
theorem isPrimeTheory_iff {P : Type u} {T : Set (Formula P)} :
    IsPrimeTheory T ↔
      (∀ B, Derivable T B → B ∈ T) ∧ Formula.bot ∉ T ∧ (∀ B C, B.or C ∈ T → B ∈ T ∨ C ∈ T) :=
  Iff.rfl

namespace IsPrimeTheory

/-- Deductive closure of a prime theory. -/
theorem mem_of_derivable {P : Type u} {T : Set (Formula P)} (hT : IsPrimeTheory T)
    {B : Formula P} (hB : Derivable T B) : B ∈ T :=
  hT.1 B hB

/-- Consistency (`⊥ ∉ T`) of a prime theory. -/
theorem bot_notMem {P : Type u} {T : Set (Formula P)} (hT : IsPrimeTheory T) :
    Formula.bot ∉ T :=
  hT.2.1

/-- Disjunction split of a prime theory. -/
theorem mem_or_mem_of_or_mem {P : Type u} {T : Set (Formula P)} (hT : IsPrimeTheory T)
    {B C : Formula P} (hOr : B.or C ∈ T) : B ∈ T ∨ C ∈ T :=
  hT.2.2 B C hOr

/-- Every `iS4h` theorem belongs to every prime theory. -/
theorem mem_of_isTheorem {P : Type u} {T : Set (Formula P)} (hT : IsPrimeTheory T)
    {B : Formula P} (hThm : IsProvable B) : B ∈ T :=
  hT.mem_of_derivable (IsTheorem.toDerivable hThm T)

/-- Modus ponens closure of a prime theory. -/
theorem mp {P : Type u} {T : Set (Formula P)} (hT : IsPrimeTheory T) {B C : Formula P}
    (hImp : B.imp C ∈ T) (hB : B ∈ T) : C ∈ T :=
  hT.mem_of_derivable (.mp (.hyp hImp) (.hyp hB))

/-- Unprovability from `T` of any formula outside a prime theory `T`. -/
theorem not_derivable_of_notMem {P : Type u} {T : Set (Formula P)} (hT : IsPrimeTheory T)
    {B : Formula P} (hNot : B ∉ T) : ¬ Derivable T B :=
  fun hDer => hNot (hT.mem_of_derivable hDer)

/-- Over an infinite supply of propositional variables, `B ∨ C ∈ T ↔ B ∈ T ∨ C ∈ T` for any prime
theory `T`. -/
theorem or_mem_iff {P : Type u} [Infinite P] {T : Set (Formula P)} (hT : IsPrimeTheory T)
    {B C : Formula P} : B.or C ∈ T ↔ B ∈ T ∨ C ∈ T := by
  refine ⟨hT.mem_or_mem_of_or_mem, ?_⟩
  rintro (hB | hC)
  · exact hT.mem_of_derivable (derivable_or_inl (.hyp hB))
  · exact hT.mem_of_derivable (derivable_or_inr (.hyp hC))

/-- Over an infinite supply of propositional variables, `B ∧ C ∈ T ↔ B ∈ T ∧ C ∈ T` for any prime
theory `T`. -/
theorem and_mem_iff {P : Type u} [Infinite P] {T : Set (Formula P)} (hT : IsPrimeTheory T)
    {B C : Formula P} : B.and C ∈ T ↔ B ∈ T ∧ C ∈ T := by
  refine ⟨fun hBC => ?_, fun ⟨hB, hC⟩ => ?_⟩
  · rcases derivable_and_iff.mp (Derivable.hyp hBC) with ⟨hB, hC⟩
    exact ⟨hT.mem_of_derivable hB, hT.mem_of_derivable hC⟩
  · exact hT.mem_of_derivable (derivable_and_iff.mpr ⟨.hyp hB, .hyp hC⟩)

end IsPrimeTheory

private theorem exists_mem_chain_finset_subset {α : Type u} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) (t : Finset α)
    (ht : (↑t : Set α) ⊆ ⋃₀ c) : ∃ Θ ∈ c, (↑t : Set α) ⊆ Θ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      rcases hcne with ⟨Θ₀, hΘ₀⟩
      exact ⟨Θ₀, hΘ₀, by simp⟩
  | @insert x s _ ih =>
      have hx : x ∈ ⋃₀ c := ht (by simp)
      have hs : (↑s : Set α) ⊆ ⋃₀ c :=
        (Finset.coe_subset.mpr (Finset.subset_insert x s)).trans ht
      rcases Set.mem_sUnion.mp hx with ⟨Θ₁, hΘ₁, hx₁⟩
      rcases ih hs with ⟨Θ₂, hΘ₂, hs₂⟩
      by_cases hEq : Θ₁ = Θ₂
      · subst hEq
        refine ⟨Θ₁, hΘ₁, ?_⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset hx₁ hs₂
      · rcases hc hΘ₁ hΘ₂ hEq with h₁₂ | h₂₁
        · refine ⟨Θ₂, hΘ₂, ?_⟩
          rw [Finset.coe_insert]
          exact Set.insert_subset (h₁₂ hx₁) hs₂
        · refine ⟨Θ₁, hΘ₁, ?_⟩
          rw [Finset.coe_insert]
          exact Set.insert_subset hx₁ (hs₂.trans h₂₁)

/-- Prime extension lemma (Lindenbaum-style separation for intuitionistic modal logic): if
`¬ Derivable Δ A`, then `Δ` extends to a prime `iS4h` theory `T` omitting `A`. -/
theorem exists_primeTheory_extension {P : Type u} [Infinite P] {Δ : Set (Formula P)}
    {A : Formula P} (hNot : ¬ Derivable Δ A) :
    ∃ T : Set (Formula P), IsPrimeTheory T ∧ Δ ⊆ T ∧ A ∉ T := by
  let S : Set (Set (Formula P)) := {Θ : Set (Formula P) | ¬ Derivable Θ A}
  have hChain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcs hc hcne
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro hDerUnion
    rcases derivable_iff_exists_finset_subset.mp hDerUnion with ⟨t, htSub, htDer⟩
    rcases exists_mem_chain_finset_subset hc hcne t htSub with ⟨Θ, hΘc, htΘ⟩
    exact hcs hΘc (htDer.mono htΘ)
  obtain ⟨T, hΔT, hNotT, hMax⟩ := zorn_subset_nonempty S hChain Δ hNot
  have hMaxDer : ∀ {B : Formula P}, B ∉ T → Derivable (insert B T) A := by
    intro B hBNot
    by_contra hNotIns
    have hSub : insert B T ⊆ T := hMax hNotIns (Set.subset_insert B T)
    exact hBNot (hSub (Set.mem_insert B T))
  refine ⟨T, ⟨?_, ?_, ?_⟩, hΔT, fun hAT => hNotT (.hyp hAT)⟩
  · intro B hDerB
    by_contra hBNot
    exact hNotT (Derivable.cut (hMaxDer hBNot) hDerB)
  · intro hBot
    exact hNotT (derivable_ex_falso (.hyp hBot))
  · intro B C hOr
    by_contra hNotOr
    push Not at hNotOr
    exact hNotT (derivable_or_elim (.hyp hOr) (hMaxDer hNotOr.1) (hMaxDer hNotOr.2))

/-- Canonical poset of prime `iS4h` theories over `P`, ordered by set inclusion `T₁.1 ⊆ T₂.1`. -/
abbrev PrimeTheory (P : Type u) : Type u :=
  {T : Set (Formula P) // IsPrimeTheory T}

namespace PrimeTheory

/-- Extensionality for `PrimeTheory P`. -/
theorem ext {P : Type u} {T₁ T₂ : PrimeTheory P} (h : T₁.1 = T₂.1) : T₁ = T₂ :=
  Subtype.ext h

/-- The canonical order on `PrimeTheory P` is inclusion of underlying formula sets. -/
theorem le_iff_subset {P : Type u} {T₁ T₂ : PrimeTheory P} : T₁ ≤ T₂ ↔ T₁.1 ⊆ T₂.1 :=
  Iff.rfl

end PrimeTheory

/-- Canonical truth upset `{T : PrimeTheory P | B ∈ T.1}` of a formula `B`. -/
def truthUpset {P : Type u} (B : Formula P) : Upset (PrimeTheory P) :=
  Upset.ofSet (X := PrimeTheory P) {T : PrimeTheory P | B ∈ T.1}
    (fun _ _ hSub hMem => PrimeTheory.le_iff_subset.mp hSub hMem)

/-- Unfolding equation for `truthUpset`. -/
theorem truthUpset_def {P : Type u} (B : Formula P) :
    truthUpset B =
      Upset.ofSet (X := PrimeTheory P) {T : PrimeTheory P | B ∈ T.1}
        (fun _ _ hSub hMem => PrimeTheory.le_iff_subset.mp hSub hMem) :=
  rfl

/-- Underlying set of `truthUpset B`. -/
theorem toSet_truthUpset {P : Type u} (B : Formula P) :
    (truthUpset B).toSet = {T : PrimeTheory P | B ∈ T.1} :=
  rfl

/-- Pointwise membership in `(truthUpset B).toSet` is formula membership `B ∈ T.1`. -/
@[simp, grind =]
theorem mem_toSet_truthUpset_iff {P : Type u} {B : Formula P} {T : PrimeTheory P} :
    T ∈ (truthUpset B).toSet ↔ B ∈ T.1 :=
  Iff.rfl

/-- Canonical truth upset of `⊥` is `⊥`. -/
theorem truthUpset_bot (P : Type u) : truthUpset (Formula.bot : Formula P) = ⊥ := by
  ext T
  simp [T.2.bot_notMem]

/-- Canonical truth upset of `B ∨ C` is `truthUpset B ⊔ truthUpset C`. -/
theorem truthUpset_or {P : Type u} [Infinite P] (B C : Formula P) :
    truthUpset (B.or C) = truthUpset B ⊔ truthUpset C := by
  ext T
  simp [T.2.or_mem_iff]

/-- Canonical truth upset of `B ∧ C` is `truthUpset B ⊓ truthUpset C`. -/
theorem truthUpset_and {P : Type u} [Infinite P] (B C : Formula P) :
    truthUpset (B.and C) = truthUpset B ⊓ truthUpset C := by
  ext T
  simp [T.2.and_mem_iff]

/-- Canonical truth upset of `B → C` is `truthUpset B ⇨ truthUpset C`. -/
theorem truthUpset_imp {P : Type u} [Infinite P] (B C : Formula P) :
    truthUpset (B.imp C) = truthUpset B ⇨ truthUpset C := by
  ext T
  rw [mem_toSet_truthUpset_iff, Upset.mem_toSet_himp_iff]
  refine ⟨fun hImp T' hSub hB => T'.2.mp (hSub hImp) hB, fun hAll => ?_⟩
  by_contra hNotImp
  have hNotDerImp : ¬ Derivable T.1 (B.imp C) := T.2.not_derivable_of_notMem hNotImp
  have hNotDerIns : ¬ Derivable (insert B T.1) C :=
    fun hIns => hNotDerImp (derivable_insert_iff.mp hIns)
  obtain ⟨T', hT'Prime, hSub, hCNot⟩ := exists_primeTheory_extension hNotDerIns
  have hLe : T ≤ ⟨T', hT'Prime⟩ := fun _ hx => hSub (Set.mem_insert_of_mem B hx)
  have hBMem : B ∈ T' := hSub (Set.mem_insert B T.1)
  exact hCNot (hAll ⟨T', hT'Prime⟩ hLe hBMem)

/-- Canonical interior operator on `Upset (PrimeTheory P)`, mapping an upset `U` to the union of
all boxed truth upsets `truthUpset C.box` contained in `U`. -/
def canonicalInteriorOp {P : Type u} (U : Upset (PrimeTheory P)) : Upset (PrimeTheory P) :=
  Upset.ofSet (X := PrimeTheory P)
    {T : PrimeTheory P | ∃ C : Formula P, (truthUpset C.box).toSet ⊆ U.toSet ∧ C.box ∈ T.1}
    (fun _ _ hSub ⟨C, hCU, hCT⟩ => ⟨C, hCU, PrimeTheory.le_iff_subset.mp hSub hCT⟩)

/-- Unfolding equation for `canonicalInteriorOp`. -/
theorem canonicalInteriorOp_def {P : Type u} (U : Upset (PrimeTheory P)) :
    canonicalInteriorOp U =
      Upset.ofSet (X := PrimeTheory P)
        {T : PrimeTheory P | ∃ C : Formula P, (truthUpset C.box).toSet ⊆ U.toSet ∧ C.box ∈ T.1}
        (fun _ _ hSub ⟨C, hCU, hCT⟩ => ⟨C, hCU, PrimeTheory.le_iff_subset.mp hSub hCT⟩) :=
  rfl

/-- Pointwise membership characterization of `canonicalInteriorOp U`. -/
@[simp, grind =]
theorem mem_toSet_canonicalInteriorOp_iff {P : Type u} {U : Upset (PrimeTheory P)}
    {T : PrimeTheory P} :
    T ∈ (canonicalInteriorOp U).toSet ↔
      ∃ C : Formula P, (truthUpset C.box).toSet ⊆ U.toSet ∧ C.box ∈ T.1 :=
  Iff.rfl

/-- Over an infinite supply of propositional variables, `canonicalInteriorOp` satisfies the
interior operator axioms `(I_1)`–`(I_4)` on `Upset (PrimeTheory P)`. -/
theorem isInteriorOperator_canonicalInteriorOp {P : Type u} [Infinite P] :
    IsInteriorOperator (canonicalInteriorOp (P := P)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    rw [Upset.le_iff_subset]
    rintro T ⟨C, hCU, hCT⟩
    exact hCU hCT
  · intro U
    rw [Upset.le_iff_subset]
    rintro T ⟨C, hCU, hCT⟩
    refine ⟨C.box, ?_, T.2.mp (T.2.mem_of_isTheorem (isTheorem_box_idem_intro C)) hCT⟩
    intro T' hT'
    exact ⟨C, hCU, T'.2.mp (T'.2.mem_of_isTheorem (isTheorem_box_elim C.box)) hT'⟩
  · intro U V
    ext T
    simp only [mem_toSet_canonicalInteriorOp_iff, Upset.toSet_inf, Set.mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hCUV, hCT⟩
      exact ⟨⟨C, fun T' hT' => (hCUV hT').1, hCT⟩, ⟨C, fun T' hT' => (hCUV hT').2, hCT⟩⟩
    · rintro ⟨⟨C₁, hC₁U, hC₁T⟩, ⟨C₂, hC₂V, hC₂T⟩⟩
      have hBoth : C₁.box.and C₂.box ∈ T.1 := T.2.and_mem_iff.mpr ⟨hC₁T, hC₂T⟩
      refine ⟨C₁.and C₂, ?_,
        T.2.mp (T.2.mem_of_isTheorem (isTheorem_box_and_iff C₁ C₂).2) hBoth⟩
      intro T' hT'
      have hSplit : C₁.box.and C₂.box ∈ T'.1 :=
        T'.2.mp (T'.2.mem_of_isTheorem (isTheorem_box_and_iff C₁ C₂).1) hT'
      rcases T'.2.and_mem_iff.mp hSplit with ⟨h₁, h₂⟩
      exact ⟨hC₁U h₁, hC₂V h₂⟩
  · ext T
    simp only [mem_toSet_canonicalInteriorOp_iff, Upset.toSet_top, Set.mem_univ, iff_true]
    exact ⟨Formula.top, Set.subset_univ _, T.2.mem_of_isTheorem isTheorem_box_top⟩

/-- Canonical interior preorder frame on `PrimeTheory P` over an infinite supply of propositional
variables. -/
def canonicalInteriorFrame (P : Type u) [Infinite P] :
    InteriorPreorderFrame (PrimeTheory P) where
  interiorOp := canonicalInteriorOp
  isInterior := by exact isInteriorOperator_canonicalInteriorOp

/-- The interior operator of `canonicalInteriorFrame P` is `canonicalInteriorOp`. -/
@[simp, grind =]
theorem canonicalInteriorFrame_interiorOp (P : Type u) [Infinite P] :
    (canonicalInteriorFrame P).interiorOp = canonicalInteriorOp :=
  rfl

/-- On the canonical frame, `canonicalInteriorOp` sends `truthUpset B` to `truthUpset B.box`. -/
theorem canonicalInteriorOp_truthUpset {P : Type u} [Infinite P] (B : Formula P) :
    canonicalInteriorOp (truthUpset B) = truthUpset B.box := by
  ext T
  rw [mem_toSet_canonicalInteriorOp_iff, mem_toSet_truthUpset_iff]
  refine ⟨?_, fun hBT => ?_⟩
  · rintro ⟨C, hCB, hCT⟩
    have hDer : Derivable {C.box} B := by
      by_contra hNotDer
      obtain ⟨T', hT'Prime, hSub, hBNot⟩ := exists_primeTheory_extension hNotDer
      have hCMem : (⟨T', hT'Prime⟩ : PrimeTheory P) ∈ (truthUpset C.box).toSet :=
        hSub (Set.mem_singleton C.box)
      exact hBNot (hCB hCMem)
    have hThmImp : IsProvable (C.box.imp B) := isTheorem_imp_iff.mpr hDer
    have hThmBox : IsProvable (C.box.imp B.box) := isTheorem_box_imp_box_of_box_imp hThmImp
    exact T.2.mp (T.2.mem_of_isTheorem hThmBox) hCT
  · refine ⟨B, ?_, hBT⟩
    intro T' hT'
    exact T'.2.mp (T'.2.mem_of_isTheorem (isTheorem_box_elim B)) hT'

/-- Canonical propositional valuation assigning each variable `p` its truth upset
`truthUpset (.var p)`. -/
def canonicalValuation (P : Type u) : P → Upset (PrimeTheory P) :=
  fun p => truthUpset (.var p)

/-- Unfolding equation for `canonicalValuation`. -/
theorem canonicalValuation_def (P : Type u) (p : P) :
    canonicalValuation P p = truthUpset (.var p) :=
  rfl

/-- Canonical Truth Lemma: in `canonicalInteriorFrame P` under `canonicalValuation P`, the upset
extension of every formula `B` equals `truthUpset B`. -/
@[simp, grind =]
theorem evalInterior_canonicalValuation {P : Type u} [Infinite P] (B : Formula P) :
    evalInterior (canonicalInteriorFrame P) (canonicalValuation P) B = truthUpset B := by
  induction B with
  | var p => rfl
  | bot => exact (truthUpset_bot P).symm
  | or B C ihB ihC => simp [ihB, ihC, truthUpset_or]
  | and B C ihB ihC => simp [ihB, ihC, truthUpset_and]
  | imp B C ihB ihC => simp [ihB, ihC, truthUpset_imp]
  | box B ihB => simp [ihB, canonicalInteriorOp_truthUpset]

/-- Pointwise Canonical Truth Lemma: `T` forces `B` in the canonical interior model if and only if
`B ∈ T.1`. -/
theorem forcesInterior_canonicalValuation_iff {P : Type u} [Infinite P]
    (T : PrimeTheory P) (B : Formula P) :
    ForcesInterior (canonicalInteriorFrame P) (canonicalValuation P) T B ↔ B ∈ T.1 := by
  simp

/-- Strong completeness of `iS4h` with respect to `i`-semantic consequence over an infinite supply
of propositional variables: `Γ ⊩_i A` implies `Γ ⊢ A`. -/
theorem completeness_interior {P : Type u} [Infinite P] {Γ : Set (Formula P)} {A : Formula P}
    (hEnt : InteriorEntails Γ A) : Derivable Γ A := by
  by_contra hNot
  obtain ⟨T, hTPrime, hΓT, hANot⟩ := exists_primeTheory_extension hNot
  let w : PrimeTheory P := ⟨T, hTPrime⟩
  have hForcesΓ : ForcesSetInterior (canonicalInteriorFrame P) (canonicalValuation P) w Γ := by
    intro B hB
    rw [forcesInterior_canonicalValuation_iff]
    exact hΓT hB
  have hForcesA : ForcesInterior (canonicalInteriorFrame P) (canonicalValuation P) w A :=
    hEnt (PrimeTheory P) (canonicalInteriorFrame P) (canonicalValuation P) w hForcesΓ
  rw [forcesInterior_canonicalValuation_iff] at hForcesA
  exact hANot hForcesA

/-- Soundness and strong completeness of `iS4h` with respect to interior preorder semantics:
`Derivable Γ A ↔ InteriorEntails Γ A`. -/
theorem derivable_iff_interiorEntails {P : Type u} [Infinite P] {Γ : Set (Formula P)}
    {A : Formula P} : Derivable Γ A ↔ InteriorEntails Γ A :=
  ⟨soundness_interior, completeness_interior⟩

/-- Unconditional specialization of soundness and strong completeness to countably infinite
propositional variables `ℕ`. -/
theorem derivable_iff_interiorEntails_nat (Γ : Set (Formula ℕ)) (A : Formula ℕ) :
    Derivable Γ A ↔ InteriorEntails Γ A :=
  derivable_iff_interiorEntails

/-! ### Semantic Counterexamples for `RightAssocDerivable` and `LiteralDerivable` -/

/-- On `Formula ℕ`, Frege's axiom `axiomA2 0 1 2` is semantically valid (`∅ ⊩_i axiomA2 0 1 2`),
whereas it is not derivable from `∅` when `(A_2)` is read right-associatively via
`RightAssocDerivable`. -/
theorem interiorEntails_axiomA2_and_not_rightAssocDerivable_nat :
    InteriorEntails ∅ (axiomA2 (0 : ℕ) 1 2) ∧
      ¬ RightAssocDerivable ∅ (axiomA2 (0 : ℕ) 1 2) :=
  ⟨soundness_interior (.ax (.prop (.a2 0 1 2))),
    not_rightAssocDerivable_empty_axiomA2_nat⟩

/-- On `Formula ℕ`, `{p₀} ⊩_i p₀ ∨ p₁` holds semantically, whereas `p₀ ∨ p₁` is not derivable
from `{p₀}` under the unweakened five-clause relation `LiteralDerivable`. -/
theorem interiorEntails_and_not_literalDerivable_nat :
    InteriorEntails {Formula.var (0 : ℕ)} (.or (.var 0) (.var 1)) ∧
      ¬ LiteralDerivable {Formula.var (0 : ℕ)} (.or (.var 0) (.var 1)) :=
  ⟨soundness_interior (derivable_or_inl (.hyp (Set.mem_singleton _))),
    not_literalDerivable_singleton_var_or 0 1⟩

/-- On `Formula ℕ`, `{p₀} ⊩_i ⊥ → p₀` holds semantically, whereas the axiom `⊥ → p₀` is not
derivable from `{p₀}` under `LiteralDerivable`. -/
theorem interiorEntails_bot_imp_and_not_literalDerivable_nat :
    InteriorEntails {Formula.var (0 : ℕ)} (.imp .bot (.var 0)) ∧
      ¬ LiteralDerivable {Formula.var (0 : ℕ)} (.imp .bot (.var 0)) :=
  ⟨soundness_interior (IsTheorem.toDerivable (isTheorem_axiomA9 (.var 0)) _),
    not_literalDerivable_singleton_var_bot_imp 0⟩

end Papers.arxiv_2608_18947
