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

public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2608_18947.InteriorSemantics
import Mathlib.Topology.Closure
import Mathlib.Topology.Order

/-!
# Upset Topologies and Up-Space Semantics for Intuitionistic Modal Logic

This module formalizes Section 4 of Andrade and Fajardo (`arXiv:2608.18947v1`), introducing upset
topologies and up-spaces on preordered sets, developing up-space valuation, worldwise forcing, and
semantic consequence for the intuitionistic modal language, establishing the mutually inverse
bijection between interior preorder frames and up-spaces, and proving semantic coincidence together
with soundness and completeness of the `iS4h` calculus with respect to up-space semantics under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.18947».IsUpsetTopology` and `Papers.«arxiv-2608.18947».UpSpace`: upset
  topologies `τ ⊆ μ(X)` on a preordered set `(X, ≤)` and bundled up-spaces `(X, ≤, τ)` backed by
  Mathlib's `TopologicalSpace X`, with open-set predicate `UpSpace.IsOpen`, topological interior
  `UpSpace.interiorSet` (`UpSpace.interiorSet_eq_sUnion`), and upset interior operator
  `UpSpace.interiorUpset`.
* `Papers.«arxiv-2608.18947».evalUp`, `Papers.«arxiv-2608.18947».ModelsUpFormula`,
  `Papers.«arxiv-2608.18947».ForcesUp`, `Papers.«arxiv-2608.18947».ValidOnUpSpace`,
  `Papers.«arxiv-2608.18947».UpEntails`, and `Papers.«arxiv-2608.18947».GlobalUpEntails`:
  recursive upset valuation interpreting `□` as topological interior, model-level global truth,
  worldwise forcing, frame validity, worldwise up-semantic consequence, and global up-semantic
  consequence.
* `Papers.«arxiv-2608.18947».InteriorPreorderFrame.toUpSpace` (`inducedUpSpace`),
  `Papers.«arxiv-2608.18947».fin3UpSpace`, and
  `Papers.«arxiv-2608.18947».UpSpace.toInteriorPreorderFrame`: the induced upset topology
  `τ_i = {a ∈ μ(X) | i(a) = a}` of an interior preorder frame (instantiated on the non-Boolean,
  non-discrete three-element chain benchmark `fin3UpSpace`) and the topological interior operator
  `i_τ` of an up-space.
* `Papers.«arxiv-2608.18947».toInteriorPreorderFrame_toUpSpace`,
  `Papers.«arxiv-2608.18947».toUpSpace_toInteriorPreorderFrame`,
  `Papers.«arxiv-2608.18947».interiorPreorderFrameEquivUpSpace`, and
  `Papers.«arxiv-2608.18947».sigmaInteriorPreorderFrameEquivUpSpace`: mutually inverse bijections
  between interior preorder frames and up-spaces, both fiberwise over a fixed `(X, ≤)` and
  globally across preordered carriers.
* `Papers.«arxiv-2608.18947».evalInterior_eq_evalUp`,
  `Papers.«arxiv-2608.18947».interiorEntails_iff_upEntails`,
  `Papers.«arxiv-2608.18947».derivable_iff_upEntails`, and
  `Papers.«arxiv-2608.18947».soundness_and_completeness_upSpace`: coincidence of formula
  evaluations and full soundness-and-completeness equivalence
  `Derivable Γ A ↔ InteriorEntails Γ A ↔ UpEntails Γ A`, together with
  `derivable_empty_iff_globalUpEntails` on the empty context and the separating counterexample
  `globalUpEntails_box_var_and_not_interiorEntails_nat` on nonempty contexts.

## Source correspondence

* Section 4 (`neighbourhood.tex`, lines 4–82):
  * Definition 4.1 (`neighbourhood.tex`, lines 8–10): `IsUpsetTopology`, `UpSpace`,
    `UpSpace.IsOpen`, `UpSpace.interiorSet`, `UpSpace.interiorSet_eq_sUnion`,
    `UpSpace.interiorUpset`
  * Definition 4.2 (`neighbourhood.tex`, lines 15–19): `evalUp`, `toSet_evalUp_box`,
    `ModelsUpFormula`, `ModelsUpSet`
  * Definition 4.3 (`neighbourhood.tex`, lines 21–23): `ForcesUp`, `ForcesSetUp`,
    `ValidOnUpSpace`, `UpEntails`, `GlobalUpEntails`, `UpEntails.toGlobalUpEntails`,
    `upEntails_empty_iff_globalUpEntails_empty`
  * Lemma 4.4 (`neighbourhood.tex`, lines 25–28): `InteriorPreorderFrame.inducedTopology`,
    `InteriorPreorderFrame.isUpsetTopology_inducedTopology`,
    `InteriorPreorderFrame.toUpSpace`, `inducedUpSpace`, `fin3UpSpace`
  * Lemma 4.5 (`neighbourhood.tex`, lines 33–35):
    `UpSpace.isInteriorOperator_interiorUpset`,
    `UpSpace.isPositiveInteriorOperator_interiorUpset`,
    `UpSpace.toInteriorPreorderFrame`
  * Theorem 4.6 (`neighbourhood.tex`, lines 45–56): `toInteriorPreorderFrame_toUpSpace`,
    `toUpSpace_toInteriorPreorderFrame`, `interiorPreorderFrameEquivUpSpace`,
    `bijective_toUpSpace`, `UpSpace.bijective_toInteriorPreorderFrame`,
    `sigmaInteriorPreorderFrameEquivUpSpace`
  * Corollary 4.7 (`\label{Corolario 6.3.7}`, `neighbourhood.tex`, lines 59–70):
    `evalInterior_eq_evalUp`, `evalUp_eq_evalInterior`, `forcesInterior_iff_forcesUp`,
    `validOnInteriorFrame_iff_validOnUpSpace`
  * Corollary 4.8 (`\label{Cor 6.3.8}`, `neighbourhood.tex`, lines 73–79):
    `interiorEntails_iff_upEntails`, `derivable_iff_upEntails`,
    `soundness_and_completeness_upSpace`, `derivable_iff_upEntails_nat`,
    `derivable_empty_iff_globalUpEntails`
-/

@[expose] public section

namespace Papers.arxiv_2608_18947

universe u v w

/-! ### Upset Topologies and Up-Spaces -/

/-- A topology `τ` on a preordered set `X` is an upset topology (`τ ⊆ μ(X)`) when every subset of
`X` open with respect to `τ` is upward closed (`IsUpperSet`). -/
def IsUpsetTopology {X : Type u} [Preorder X] (τ : TopologicalSpace X) : Prop :=
  ∀ s : Set X, τ.IsOpen s → IsUpperSet s

/-- Unfolding equation for `IsUpsetTopology`. -/
theorem isUpsetTopology_def {X : Type u} [Preorder X] (τ : TopologicalSpace X) :
    IsUpsetTopology τ = (∀ s : Set X, τ.IsOpen s → IsUpperSet s) :=
  rfl

/-- Equivalence characterization of `IsUpsetTopology`. -/
theorem isUpsetTopology_iff {X : Type u} [Preorder X] {τ : TopologicalSpace X} :
    IsUpsetTopology τ ↔ ∀ s : Set X, τ.IsOpen s → IsUpperSet s :=
  Iff.rfl

/-- An up-space `(X, ≤, τ)` on a preordered set `X` bundles a topology `topologicalSpace` on `X`
together with the condition `isOpen_isUpperSet` that every open subset is upward closed. -/
@[ext]
structure UpSpace (X : Type u) [Preorder X] : Type u where
  /-- Underlying topology `τ` on `X`. -/
  topologicalSpace : TopologicalSpace X
  /-- Every open set of `topologicalSpace` is an upper set with respect to `≤`. -/
  isOpen_isUpperSet : IsUpsetTopology topologicalSpace

namespace UpSpace

section Preorder

variable {X : Type u} [Preorder X]

/-- Openness of `s : Set X` in the underlying topology of an up-space `C`. -/
def IsOpen (C : UpSpace X) (s : Set X) : Prop :=
  C.topologicalSpace.IsOpen s

/-- Unfolding equation for `UpSpace.IsOpen`. -/
theorem isOpen_def (C : UpSpace X) (s : Set X) :
    C.IsOpen s = C.topologicalSpace.IsOpen s :=
  rfl

/-- Equivalence characterization of `UpSpace.IsOpen`. -/
theorem isOpen_iff {C : UpSpace X} {s : Set X} :
    C.IsOpen s ↔ C.topologicalSpace.IsOpen s :=
  Iff.rfl

/-- Every open set of an up-space is upward closed. -/
theorem IsOpen.isUpperSet {C : UpSpace X} {s : Set X} (hs : C.IsOpen s) : IsUpperSet s :=
  C.isOpen_isUpperSet s hs

/-- Two up-spaces on `X` are equal if and only if they have the same open sets. -/
theorem ext_isOpen {C₁ C₂ : UpSpace X} :
    C₁ = C₂ ↔ ∀ s : Set X, C₁.IsOpen s ↔ C₂.IsOpen s := by
  rw [UpSpace.ext_iff, TopologicalSpace.ext_iff]
  rfl

/-- The whole space `Set.univ` is open in every up-space. -/
@[simp, grind .]
theorem isOpen_univ (C : UpSpace X) : C.IsOpen Set.univ :=
  @_root_.isOpen_univ X C.topologicalSpace

/-- The empty set `∅` is open in every up-space. -/
@[simp, grind .]
theorem isOpen_empty (C : UpSpace X) : C.IsOpen ∅ :=
  @_root_.isOpen_empty X C.topologicalSpace

/-- Binary intersections of open sets in an up-space are open. -/
theorem IsOpen.inter {C : UpSpace X} {s t : Set X} (hs : C.IsOpen s) (ht : C.IsOpen t) :
    C.IsOpen (s ∩ t) :=
  @_root_.IsOpen.inter X C.topologicalSpace s t hs ht

/-- Binary unions of open sets in an up-space are open. -/
theorem IsOpen.union {C : UpSpace X} {s t : Set X} (hs : C.IsOpen s) (ht : C.IsOpen t) :
    C.IsOpen (s ∪ t) :=
  @_root_.IsOpen.union X s t C.topologicalSpace hs ht

/-- Arbitrary unions of open sets in an up-space are open. -/
theorem isOpen_sUnion {C : UpSpace X} {S : Set (Set X)} (hS : ∀ t ∈ S, C.IsOpen t) :
    C.IsOpen (⋃₀ S) :=
  @_root_.isOpen_sUnion X C.topologicalSpace S hS

/-- Topological interior `s°` of a subset `s : Set X` with respect to `C.topologicalSpace`. -/
def interiorSet (C : UpSpace X) (s : Set X) : Set X :=
  @interior X C.topologicalSpace s

/-- Unfolding equation for `UpSpace.interiorSet`. -/
theorem interiorSet_def (C : UpSpace X) (s : Set X) :
    C.interiorSet s = @interior X C.topologicalSpace s :=
  rfl

/-- The topological interior `C.interiorSet s` is always open in `C`. -/
theorem isOpen_interiorSet (C : UpSpace X) (s : Set X) : C.IsOpen (C.interiorSet s) :=
  @isOpen_interior X C.topologicalSpace s

/-- Deflation inclusion `C.interiorSet s ⊆ s` for the topological interior. -/
theorem interiorSet_subset (C : UpSpace X) (s : Set X) : C.interiorSet s ⊆ s :=
  @interior_subset X C.topologicalSpace s

/-- Maximality of `C.interiorSet s` among open subsets contained in `s`. -/
theorem subset_interiorSet {C : UpSpace X} {a s : Set X} (ha : C.IsOpen a) (has : a ⊆ s) :
    a ⊆ C.interiorSet s :=
  @interior_maximal X C.topologicalSpace s a has ha

/-- Explicit union formula `s° = ⋃ {a ∈ τ | a ⊆ s}` for `UpSpace.interiorSet`, matching the
set-theoretic definition of topological interior. -/
theorem interiorSet_eq_sUnion (C : UpSpace X) (s : Set X) :
    C.interiorSet s = ⋃₀ {a : Set X | C.IsOpen a ∧ a ⊆ s} :=
  Set.Subset.antisymm
    (Set.subset_sUnion_of_mem ⟨C.isOpen_interiorSet s, C.interiorSet_subset s⟩)
    (Set.sUnion_subset fun _ ⟨haOpen, haSub⟩ => C.subset_interiorSet haOpen haSub)

/-- Pointwise membership characterization of `C.interiorSet s`. -/
theorem mem_interiorSet_iff {C : UpSpace X} {s : Set X} {x : X} :
    x ∈ C.interiorSet s ↔ ∃ a : Set X, C.IsOpen a ∧ a ⊆ s ∧ x ∈ a := by
  rw [interiorSet_eq_sUnion, Set.mem_sUnion]
  simp only [Set.mem_ofPred_eq, and_assoc]

/-- An open set of `C` equals its own topological interior. -/
theorem IsOpen.interiorSet_eq {C : UpSpace X} {s : Set X} (hs : C.IsOpen s) :
    C.interiorSet s = s :=
  @IsOpen.interior_eq X C.topologicalSpace s hs

/-- A subset `s : Set X` is a fixed point of `C.interiorSet` if and only if it is open in `C`. -/
theorem interiorSet_eq_self_iff_isOpen {C : UpSpace X} {s : Set X} :
    C.interiorSet s = s ↔ C.IsOpen s :=
  @interior_eq_iff_isOpen X C.topologicalSpace s

/-- Topological interior of `Set.univ` in `C` is `Set.univ`. -/
@[simp, grind =]
theorem interiorSet_univ (C : UpSpace X) : C.interiorSet Set.univ = Set.univ :=
  @interior_univ X C.topologicalSpace

/-- Topological interior of `∅` in `C` is `∅`. -/
@[simp, grind =]
theorem interiorSet_empty (C : UpSpace X) : C.interiorSet ∅ = ∅ :=
  @interior_empty X C.topologicalSpace

/-- Topological interior in `C` distributes over binary intersections. -/
@[simp, grind =]
theorem interiorSet_inter (C : UpSpace X) (s t : Set X) :
    C.interiorSet (s ∩ t) = C.interiorSet s ∩ C.interiorSet t :=
  @interior_inter X C.topologicalSpace s t

/-- Idempotence `(s°)° = s°` of `C.interiorSet`. -/
@[simp, grind =]
theorem interiorSet_idem (C : UpSpace X) (s : Set X) :
    C.interiorSet (C.interiorSet s) = C.interiorSet s :=
  @interior_interior X C.topologicalSpace s

/-- Monotonicity of `C.interiorSet` with respect to subset inclusion. -/
theorem interiorSet_mono {C : UpSpace X} {s t : Set X} (h : s ⊆ t) :
    C.interiorSet s ⊆ C.interiorSet t :=
  @interior_mono X C.topologicalSpace s t h

/-- Because `C.interiorSet s` is open in the upset topology `C`, it is always an upper set. -/
theorem isUpperSet_interiorSet (C : UpSpace X) (s : Set X) :
    IsUpperSet (C.interiorSet s) :=
  (C.isOpen_interiorSet s).isUpperSet

/-- Topological interior operator `i_τ : Upset X → Upset X` induced by an up-space `C`, sending
each upset `b` to the upset `(b.toSet)°`. -/
def interiorUpset (C : UpSpace X) (b : Upset X) : Upset X :=
  Upset.ofSet (C.interiorSet b.toSet) (C.isUpperSet_interiorSet b.toSet)

/-- Unfolding equation for `UpSpace.interiorUpset`. -/
theorem interiorUpset_def (C : UpSpace X) (b : Upset X) :
    C.interiorUpset b = Upset.ofSet (C.interiorSet b.toSet) (C.isUpperSet_interiorSet b.toSet) :=
  rfl

/-- Underlying set of `C.interiorUpset b` is the topological interior `C.interiorSet b.toSet`. -/
@[simp, grind =]
theorem toSet_interiorUpset (C : UpSpace X) (b : Upset X) :
    (C.interiorUpset b).toSet = C.interiorSet b.toSet :=
  Upset.toSet_ofSet _ _

/-- Deflation `i_τ(b) ≤ b` of `C.interiorUpset` in `Upset X`. -/
theorem interiorUpset_le_self (C : UpSpace X) (b : Upset X) : C.interiorUpset b ≤ b :=
  Upset.le_iff_subset.mpr (C.interiorSet_subset b.toSet)

/-- Top preservation `i_τ(⊤) = ⊤` for `C.interiorUpset`. -/
@[simp, grind =]
theorem interiorUpset_top (C : UpSpace X) : C.interiorUpset ⊤ = ⊤ := by
  ext x
  simp

/-- Bottom preservation `i_τ(⊥) = ⊥` for `C.interiorUpset`. -/
@[simp, grind =]
theorem interiorUpset_bot (C : UpSpace X) : C.interiorUpset ⊥ = ⊥ := by
  ext x
  simp

/-- Binary meet preservation `i_τ(a ⊓ b) = i_τ(a) ⊓ i_τ(b)` for `C.interiorUpset`. -/
@[simp, grind =]
theorem interiorUpset_inf (C : UpSpace X) (a b : Upset X) :
    C.interiorUpset (a ⊓ b) = C.interiorUpset a ⊓ C.interiorUpset b := by
  ext x
  simp

/-- Idempotence `i_τ(i_τ(b)) = i_τ(b)` for `C.interiorUpset`. -/
@[simp, grind =]
theorem interiorUpset_idem (C : UpSpace X) (b : Upset X) :
    C.interiorUpset (C.interiorUpset b) = C.interiorUpset b := by
  ext x
  simp

/-- Monotonicity of `C.interiorUpset`. -/
theorem interiorUpset_mono (C : UpSpace X) : Monotone C.interiorUpset :=
  fun _ _ h => Upset.le_iff_subset.mpr (C.interiorSet_mono (Upset.le_iff_subset.mp h))

/-- An upset `b : Upset X` is fixed by `C.interiorUpset` if and only if `b.toSet` is open in `C`. -/
theorem interiorUpset_eq_self_iff_isOpen {C : UpSpace X} {b : Upset X} :
    C.interiorUpset b = b ↔ C.IsOpen b.toSet := by
  rw [← Upset.toSet_inj, toSet_interiorUpset, interiorSet_eq_self_iff_isOpen]

end Preorder

end UpSpace

/-! ### Up-Space Valuation, Global Truth, Worldwise Forcing, and Consequence -/

/-- Recursive extension `V : Formula P → Upset X` of a propositional upset valuation
`v : P → Upset X` on an up-space `C : UpSpace X`, interpreting `□A` as the topological interior
upset `C.interiorUpset (evalUp C v A)`. -/
def evalUp {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) : Formula P → Upset X
  | .var p => v p
  | .bot => ⊥
  | .or A B => evalUp C v A ⊔ evalUp C v B
  | .and A B => evalUp C v A ⊓ evalUp C v B
  | .imp A B => evalUp C v A ⇨ evalUp C v B
  | .box A => C.interiorUpset (evalUp C v A)

/-- Structural unfolding equation for `evalUp` across all formula constructors. -/
theorem evalUp_def {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A : Formula P) :
    evalUp C v A =
      match A with
      | .var p => v p
      | .bot => ⊥
      | .or B D => evalUp C v B ⊔ evalUp C v D
      | .and B D => evalUp C v B ⊓ evalUp C v D
      | .imp B D => evalUp C v B ⇨ evalUp C v D
      | .box B => C.interiorUpset (evalUp C v B) := by
  cases A <;> rfl

/-- `evalUp` on a propositional variable returns its assigned upset. -/
@[simp, grind =]
theorem evalUp_var {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (p : P) :
    evalUp C v (.var p) = v p :=
  rfl

/-- `evalUp` maps `⊥` to the bottom upset `⊥`. -/
@[simp, grind =]
theorem evalUp_bot {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) :
    evalUp C v (.bot : Formula P) = ⊥ :=
  rfl

/-- `evalUp` maps disjunction `A ∨ B` to join `⊔` in `Upset X`. -/
@[simp, grind =]
theorem evalUp_or {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalUp C v (A.or B) = evalUp C v A ⊔ evalUp C v B :=
  rfl

/-- `evalUp` maps conjunction `A ∧ B` to meet `⊓` in `Upset X`. -/
@[simp, grind =]
theorem evalUp_and {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalUp C v (A.and B) = evalUp C v A ⊓ evalUp C v B :=
  rfl

/-- `evalUp` maps implication `A → B` to Heyting implication `⇨` in `Upset X`. -/
@[simp, grind =]
theorem evalUp_imp {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalUp C v (A.imp B) = evalUp C v A ⇨ evalUp C v B :=
  rfl

/-- `evalUp` maps `□A` to `C.interiorUpset (evalUp C v A)`. -/
@[simp, grind =]
theorem evalUp_box {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A : Formula P) :
    evalUp C v A.box = C.interiorUpset (evalUp C v A) :=
  rfl

/-- `evalUp` maps derived `⊤` (`⊥ → ⊥`) to `⊤ : Upset X`. -/
@[simp, grind =]
theorem evalUp_top {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) :
    evalUp C v (Formula.top : Formula P) = ⊤ := by
  simp [Formula.top_def]

/-- `evalUp` maps derived negation `¬A` to the pseudocomplement `(evalUp C v A)ᶜ`. -/
@[simp, grind =]
theorem evalUp_neg {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A : Formula P) :
    evalUp C v A.neg = (evalUp C v A)ᶜ := by
  simp [Formula.neg_def]

/-- `evalUp` maps derived bi-implication `A ↔ B` to the meet of the two Heyting implications. -/
@[simp, grind =]
theorem evalUp_iff {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalUp C v (A.iff B) =
      (evalUp C v A ⇨ evalUp C v B) ⊓ (evalUp C v B ⇨ evalUp C v A) := by
  simp [Formula.iff_def]

/-- Set-level equation for `evalUp` on a propositional variable. -/
theorem toSet_evalUp_var {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (p : P) :
    (evalUp C v (.var p)).toSet = (v p).toSet :=
  rfl

/-- Set-level equation for `evalUp` on `⊥`: `V(⊥) = ∅`. -/
theorem toSet_evalUp_bot {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) :
    (evalUp C v (.bot : Formula P)).toSet = ∅ :=
  rfl

/-- Set-level equation for `evalUp` on conjunction: `V(A ∧ B) = V(A) ∩ V(B)`. -/
theorem toSet_evalUp_and {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (A B : Formula P) :
    (evalUp C v (A.and B)).toSet = (evalUp C v A).toSet ∩ (evalUp C v B).toSet :=
  rfl

/-- Set-level equation for `evalUp` on disjunction: `V(A ∨ B) = V(A) ∪ V(B)`. -/
theorem toSet_evalUp_or {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (A B : Formula P) :
    (evalUp C v (A.or B)).toSet = (evalUp C v A).toSet ∪ (evalUp C v B).toSet :=
  rfl

/-- Set-level equation for `evalUp` on implication: `V(A → B) = V(A) ⇨ V(B)`. -/
theorem toSet_evalUp_imp {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (A B : Formula P) :
    (evalUp C v (A.imp B)).toSet = (evalUp C v A ⇨ evalUp C v B).toSet :=
  rfl

/-- Set-level equation for `evalUp` on `□A`: `V(□A) = (V(A))°`. -/
theorem toSet_evalUp_box {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (A : Formula P) :
    (evalUp C v A.box).toSet = C.interiorSet (evalUp C v A).toSet := by
  simp

/-- Semantic substitution lemma for `evalUp`: evaluating `A.subst σ` under `v` coincides with
evaluating `A` under `fun p => evalUp C v (σ p)`. -/
theorem evalUp_subst {P : Type u} {Q : Type v} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : Q → Upset X) (σ : P → Formula Q) (A : Formula P) :
    evalUp C v (A.subst σ) = evalUp C (fun p => evalUp C v (σ p)) A := by
  induction A <;> simp_all

/-- Global truth `(C, v) ⊩ A` of a formula `A` in an up-space `C` under valuation `v`, holding when
`evalUp C v A = ⊤` (equivalently `V(A) = Set.univ`). -/
def ModelsUpFormula {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A : Formula P) : Prop :=
  evalUp C v A = ⊤

/-- Unfolding equation for `ModelsUpFormula`. -/
theorem modelsUpFormula_def {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A : Formula P) :
    ModelsUpFormula C v A = (evalUp C v A = ⊤) :=
  rfl

/-- Equivalence characterization of `ModelsUpFormula`. -/
theorem modelsUpFormula_iff {P : Type u} {X : Type w} [Preorder X] {C : UpSpace X}
    {v : P → Upset X} {A : Formula P} :
    ModelsUpFormula C v A ↔ evalUp C v A = ⊤ :=
  Iff.rfl

/-- Global truth `ModelsUpFormula C v A` holds if and only if `(evalUp C v A).toSet = Set.univ`. -/
theorem modelsUpFormula_iff_toSet_eq_univ {P : Type u} {X : Type w} [Preorder X] {C : UpSpace X}
    {v : P → Upset X} {A : Formula P} :
    ModelsUpFormula C v A ↔ (evalUp C v A).toSet = Set.univ := by
  rw [modelsUpFormula_iff, Upset.eq_top_iff_toSet_eq_univ]

/-- Global truth `(C, v) ⊩ Γ` of a set of formulas `Γ`, holding when every `B ∈ Γ` is globally
true in `(C, v)`. -/
def ModelsUpSet {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (Γ : Set (Formula P)) : Prop :=
  ∀ B ∈ Γ, ModelsUpFormula C v B

/-- Unfolding equation for `ModelsUpSet`. -/
theorem modelsUpSet_def {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (Γ : Set (Formula P)) :
    ModelsUpSet C v Γ = (∀ B ∈ Γ, ModelsUpFormula C v B) :=
  rfl

/-- Equivalence characterization of `ModelsUpSet`. -/
theorem modelsUpSet_iff {P : Type u} {X : Type w} [Preorder X] {C : UpSpace X}
    {v : P → Upset X} {Γ : Set (Formula P)} :
    ModelsUpSet C v Γ ↔ ∀ B ∈ Γ, ModelsUpFormula C v B :=
  Iff.rfl

/-- The empty set of formulas is globally true under every up-space valuation. -/
@[simp]
theorem modelsUpSet_empty {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) :
    ModelsUpSet C v (∅ : Set (Formula P)) :=
  fun _ h => False.elim h

/-- Global truth of a singleton context `{B}` reduces to `ModelsUpFormula C v B`. -/
@[simp]
theorem modelsUpSet_singleton_iff {P : Type u} {X : Type w} [Preorder X] {C : UpSpace X}
    {v : P → Upset X} {B : Formula P} :
    ModelsUpSet C v {B} ↔ ModelsUpFormula C v B := by
  simp [modelsUpSet_iff]

/-- Worldwise forcing `(C, v), x ⊩ A` on an up-space `C`, defined by `x ∈ (evalUp C v A).toSet`. -/
def ForcesUp {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (x : X) (A : Formula P) : Prop :=
  x ∈ (evalUp C v A).toSet

/-- Unfolding equation for `ForcesUp`. -/
theorem forcesUp_def {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesUp C v x A = (x ∈ (evalUp C v A).toSet) :=
  rfl

/-- Equivalence characterization of `ForcesUp`. -/
@[simp, grind =]
theorem forcesUp_iff {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesUp C v x A ↔ x ∈ (evalUp C v A).toSet :=
  Iff.rfl

/-- Intuitionistic heredity (upward persistence) of worldwise forcing along `x ≤ y` on an
up-space. -/
theorem ForcesUp.mono {P : Type u} {X : Type w} [Preorder X] {C : UpSpace X}
    {v : P → Upset X} {x y : X} {A : Formula P} (hxy : x ≤ y)
    (hx : ForcesUp C v x A) : ForcesUp C v y A :=
  (evalUp C v A).mem_toSet_of_le hxy hx

/-- Global truth `ModelsUpFormula C v A` holds if and only if every world `x : X` forces `A`. -/
theorem modelsUpFormula_iff_forall_forcesUp {P : Type u} {X : Type w} [Preorder X] {C : UpSpace X}
    {v : P → Upset X} {A : Formula P} :
    ModelsUpFormula C v A ↔ ∀ x : X, ForcesUp C v x A := by
  rw [modelsUpFormula_iff_toSet_eq_univ, Set.eq_univ_iff_forall]
  rfl

/-- Worldwise forcing `(C, v), x ⊩ Γ` of a set of formulas `Γ` at `x : X`. -/
def ForcesSetUp {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (x : X) (Γ : Set (Formula P)) : Prop :=
  ∀ B ∈ Γ, ForcesUp C v x B

/-- Unfolding equation for `ForcesSetUp`. -/
theorem forcesSetUp_def {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (x : X) (Γ : Set (Formula P)) :
    ForcesSetUp C v x Γ = (∀ B ∈ Γ, ForcesUp C v x B) :=
  rfl

/-- Equivalence characterization of `ForcesSetUp`. -/
theorem forcesSetUp_iff {P : Type u} {X : Type w} [Preorder X]
    {C : UpSpace X} {v : P → Upset X} {x : X} {Γ : Set (Formula P)} :
    ForcesSetUp C v x Γ ↔ ∀ B ∈ Γ, ForcesUp C v x B :=
  Iff.rfl

/-- The empty set of formulas is forced at every world of every up-space. -/
@[simp]
theorem forcesSetUp_empty {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (x : X) :
    ForcesSetUp C v x (∅ : Set (Formula P)) :=
  fun _ h => False.elim h

/-- Frame validity `C ⊩ A` of a formula `A` on an up-space `C`, requiring `ModelsUpFormula C v A`
(`evalUp C v A = ⊤`) for every valuation `v : P → Upset X`. -/
def ValidOnUpSpace {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (A : Formula P) : Prop :=
  ∀ v : P → Upset X, ModelsUpFormula C v A

/-- Unfolding equation for `ValidOnUpSpace`. -/
theorem validOnUpSpace_def {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (A : Formula P) :
    ValidOnUpSpace C A = (∀ v : P → Upset X, ModelsUpFormula C v A) :=
  rfl

/-- Equivalence characterization of `ValidOnUpSpace`. -/
theorem validOnUpSpace_iff {P : Type u} {X : Type w} [Preorder X]
    {C : UpSpace X} {A : Formula P} :
    ValidOnUpSpace C A ↔ ∀ v : P → Upset X, ModelsUpFormula C v A :=
  Iff.rfl

/-- `ValidOnUpSpace C A` holds if and only if `evalUp C v A = ⊤` for every valuation `v`. -/
theorem validOnUpSpace_iff_evalUp_eq_top {P : Type u} {X : Type w} [Preorder X]
    {C : UpSpace X} {A : Formula P} :
    ValidOnUpSpace C A ↔ ∀ v : P → Upset X, evalUp C v A = ⊤ :=
  Iff.rfl

/-- A formula is valid on `C` if and only if it is forced at every world `x : X` under every
valuation `v`. -/
theorem validOnUpSpace_iff_forall_forcesUp {P : Type u} {X : Type w} [Preorder X]
    {C : UpSpace X} {A : Formula P} :
    ValidOnUpSpace C A ↔ ∀ (v : P → Upset X) (x : X), ForcesUp C v x A := by
  simp only [validOnUpSpace_iff, modelsUpFormula_iff_forall_forcesUp]

/-- Local (worldwise) up-semantic consequence `Γ ⊩_T A`: for every preordered set `X`, up-space
`C : UpSpace X`, valuation `v : P → Upset X`, and world `x : X`, forcing `Γ` at `x` implies
forcing `A` at `x`. -/
def UpEntails {P : Type u} (Γ : Set (Formula P)) (A : Formula P) : Prop :=
  ∀ (X : Type u) [Preorder X] (C : UpSpace X) (v : P → Upset X) (x : X),
    ForcesSetUp C v x Γ → ForcesUp C v x A

/-- Unfolding equation for `UpEntails`. -/
theorem upEntails_def {P : Type u} (Γ : Set (Formula P)) (A : Formula P) :
    UpEntails Γ A =
      (∀ (X : Type u) [Preorder X] (C : UpSpace X) (v : P → Upset X) (x : X),
        ForcesSetUp C v x Γ → ForcesUp C v x A) :=
  rfl

/-- Equivalence characterization of `UpEntails`. -/
theorem upEntails_iff {P : Type u} {Γ : Set (Formula P)} {A : Formula P} :
    UpEntails Γ A ↔
      ∀ (X : Type u) [Preorder X] (C : UpSpace X) (v : P → Upset X) (x : X),
        ForcesSetUp C v x Γ → ForcesUp C v x A :=
  Iff.rfl

/-- Global up-semantic consequence: for every preordered set `X`, up-space `C : UpSpace X`, and
valuation `v : P → Upset X`, if `ModelsUpSet C v Γ` holds (`V(B) = X` for every `B ∈ Γ`), then
`ModelsUpFormula C v A` holds (`V(A) = X`). -/
def GlobalUpEntails {P : Type u} (Γ : Set (Formula P)) (A : Formula P) : Prop :=
  ∀ (X : Type u) [Preorder X] (C : UpSpace X) (v : P → Upset X),
    ModelsUpSet C v Γ → ModelsUpFormula C v A

/-- Unfolding equation for `GlobalUpEntails`. -/
theorem globalUpEntails_def {P : Type u} (Γ : Set (Formula P)) (A : Formula P) :
    GlobalUpEntails Γ A =
      (∀ (X : Type u) [Preorder X] (C : UpSpace X) (v : P → Upset X),
        ModelsUpSet C v Γ → ModelsUpFormula C v A) :=
  rfl

/-- Equivalence characterization of `GlobalUpEntails`. -/
theorem globalUpEntails_iff {P : Type u} {Γ : Set (Formula P)} {A : Formula P} :
    GlobalUpEntails Γ A ↔
      ∀ (X : Type u) [Preorder X] (C : UpSpace X) (v : P → Upset X),
        ModelsUpSet C v Γ → ModelsUpFormula C v A :=
  Iff.rfl

/-- Local up-semantic consequence `UpEntails Γ A` implies global up-semantic consequence
`GlobalUpEntails Γ A`. -/
theorem UpEntails.toGlobalUpEntails {P : Type u} {Γ : Set (Formula P)} {A : Formula P}
    (h : UpEntails Γ A) : GlobalUpEntails Γ A := by
  intro X _ C v hΓ
  rw [modelsUpFormula_iff_forall_forcesUp]
  intro x
  exact h X C v x fun B hB => (modelsUpFormula_iff_forall_forcesUp.mp (hΓ B hB)) x

/-- On the empty context `∅`, worldwise `UpEntails` and model-global `GlobalUpEntails` coincide. -/
theorem upEntails_empty_iff_globalUpEntails_empty {P : Type u} {A : Formula P} :
    UpEntails (∅ : Set (Formula P)) A ↔ GlobalUpEntails ∅ A := by
  refine ⟨UpEntails.toGlobalUpEntails, fun h X _ C v x _ => ?_⟩
  exact modelsUpFormula_iff_forall_forcesUp.mp (h X C v (modelsUpSet_empty C v)) x

/-! ### Mutual Translations and Bijection Between Interior Preorder Frames and Up-Spaces -/

namespace InteriorPreorderFrame

section Preorder

variable {X : Type u} [Preorder X]

/-- Topology `τ_i` induced on `X` by an interior preorder frame `F`, whose open subsets are the
underlying sets of fixed points `{a ∈ μ(X) | F.interiorOp a = a}`. -/
@[instance_reducible]
def inducedTopology (F : InteriorPreorderFrame X) : TopologicalSpace X where
  IsOpen s := ∃ a : Upset X, a.toSet = s ∧ F.interiorOp a = a
  isOpen_univ := by
    exact ⟨⊤, Upset.toSet_top, F.interiorOp_top⟩
  isOpen_inter := by
    rintro s t ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    refine ⟨a ⊓ b, Upset.toSet_inf a b, ?_⟩
    rw [F.interiorOp_inf, ha, hb]
  isOpen_sUnion := by
    intro S hS
    let U : Set (Upset X) := {a : Upset X | a.toSet ∈ S ∧ F.interiorOp a = a}
    refine ⟨sSup U, ?_, ?_⟩
    · ext x
      rw [Upset.toSet_sSup, Set.mem_iUnion₂, Set.mem_sUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ⟨haS, -⟩, hxa⟩
        exact ⟨a.toSet, haS, hxa⟩
      · rintro ⟨t, htS, hxt⟩
        rcases hS t htS with ⟨a, rfl, ha⟩
        exact ⟨a, ⟨htS, ha⟩, hxt⟩
    · refine le_antisymm (F.le_self (sSup U)) (sSup_le fun a ha => ?_)
      simpa only [ha.2] using F.monotone (le_sSup ha)

/-- Characterization of open sets in `F.inducedTopology`. -/
theorem isOpen_inducedTopology_iff {F : InteriorPreorderFrame X} {s : Set X} :
    F.inducedTopology.IsOpen s ↔ ∃ a : Upset X, a.toSet = s ∧ F.interiorOp a = a :=
  Iff.rfl

/-- Every open set of `F.inducedTopology` is an upper set, so `F.inducedTopology` is an upset
topology. -/
theorem isUpsetTopology_inducedTopology (F : InteriorPreorderFrame X) :
    IsUpsetTopology F.inducedTopology := by
  rintro s ⟨a, rfl, -⟩
  exact a.isUpperSet_toSet

/-- Up-space `(X, ≤, τ_i)` induced by an interior preorder frame `F = (X, ≤, i)`. -/
def toUpSpace (F : InteriorPreorderFrame X) : UpSpace X where
  topologicalSpace := F.inducedTopology
  isOpen_isUpperSet := by exact F.isUpsetTopology_inducedTopology

/-- Underlying topology of `F.toUpSpace` is `F.inducedTopology`. -/
@[simp, grind =]
theorem toUpSpace_topologicalSpace (F : InteriorPreorderFrame X) :
    F.toUpSpace.topologicalSpace = F.inducedTopology :=
  rfl

/-- A subset `s : Set X` is open in `F.toUpSpace` if and only if `s` is the underlying set of an
upset `a` fixed by `F.interiorOp`. -/
theorem isOpen_toUpSpace_iff {F : InteriorPreorderFrame X} {s : Set X} :
    F.toUpSpace.IsOpen s ↔ ∃ a : Upset X, a.toSet = s ∧ F.interiorOp a = a :=
  Iff.rfl

/-- Equivalent characterization of openness in `F.toUpSpace` via `IsUpperSet s` and
`Upset.ofSet`. -/
theorem isOpen_toUpSpace_iff_ofSet {F : InteriorPreorderFrame X} {s : Set X} :
    F.toUpSpace.IsOpen s ↔
      ∃ hs : IsUpperSet s, F.interiorOp (Upset.ofSet s hs) = Upset.ofSet s hs := by
  rw [isOpen_toUpSpace_iff]
  refine ⟨?_, fun ⟨hs, hFix⟩ => ⟨Upset.ofSet s hs, Upset.toSet_ofSet s hs, hFix⟩⟩
  rintro ⟨a, rfl, ha⟩
  exact ⟨a.isUpperSet_toSet, by simpa using ha⟩

/-- For an upset `a : Upset X`, `a.toSet` is open in `F.toUpSpace` iff `F.interiorOp a = a`. -/
theorem isOpen_toUpSpace_toSet_iff {F : InteriorPreorderFrame X} {a : Upset X} :
    F.toUpSpace.IsOpen a.toSet ↔ F.interiorOp a = a := by
  rw [isOpen_toUpSpace_iff]
  refine ⟨?_, fun ha => ⟨a, rfl, ha⟩⟩
  rintro ⟨b, hEq, hb⟩
  exact Upset.toSet_inj.mp hEq ▸ hb

/-- The topological interior upset operator of `F.toUpSpace` recovers `F.interiorOp` on every
upset `b : Upset X`. -/
@[simp, grind =]
theorem toUpSpace_interiorUpset (F : InteriorPreorderFrame X) (b : Upset X) :
    F.toUpSpace.interiorUpset b = F.interiorOp b := by
  refine le_antisymm ?_ ?_
  · rw [Upset.le_iff_subset, UpSpace.toSet_interiorUpset, UpSpace.interiorSet_eq_sUnion]
    rintro x ⟨s, ⟨⟨a, rfl, ha⟩, hab⟩, hxs⟩
    have hLe : a ≤ F.interiorOp b := ha ▸ F.monotone (Upset.le_iff_subset.mpr hab)
    exact Upset.le_iff_subset.mp hLe hxs
  · rw [Upset.le_iff_subset, UpSpace.toSet_interiorUpset]
    have hOpen : F.toUpSpace.IsOpen (F.interiorOp b).toSet :=
      isOpen_toUpSpace_toSet_iff.mpr (F.interiorOp_idem b)
    exact F.toUpSpace.subset_interiorSet hOpen (Upset.le_iff_subset.mp (F.le_self b))

end Preorder

end InteriorPreorderFrame

/-- Induced up-space `(X, ≤, τ_i)` associated with an interior preorder frame `F`. -/
def inducedUpSpace {X : Type u} [Preorder X] (F : InteriorPreorderFrame X) : UpSpace X :=
  F.toUpSpace

/-- Unfolding equation for `inducedUpSpace`. -/
@[simp, grind =]
theorem inducedUpSpace_def {X : Type u} [Preorder X] (F : InteriorPreorderFrame X) :
    inducedUpSpace F = F.toUpSpace :=
  rfl

/-- Concrete non-Boolean, non-discrete up-space on the three-element linear chain `Fin 3`,
induced by `fin3InteriorFrame`. -/
noncomputable def fin3UpSpace : UpSpace (Fin 3) :=
  fin3InteriorFrame.toUpSpace

/-- Unfolding equation for `fin3UpSpace`. -/
theorem fin3UpSpace_def : fin3UpSpace = fin3InteriorFrame.toUpSpace :=
  rfl

/-- On `fin3UpSpace`, the proper nonempty upset `fin3MidUpset` (`{1, 2}`) is not open and has
empty interior upset `⊥`, witnessing a genuine non-Boolean, non-Alexandrov up-space. -/
theorem fin3UpSpace_not_isOpen_mid :
    ¬ fin3UpSpace.IsOpen fin3MidUpset.toSet ∧
      fin3UpSpace.interiorUpset fin3MidUpset = ⊥ := by
  rw [fin3UpSpace_def, InteriorPreorderFrame.isOpen_toUpSpace_toSet_iff,
    InteriorPreorderFrame.toUpSpace_interiorUpset]
  exact ⟨fin3InteriorFrame_apply_mid.2, fin3InteriorFrame_apply_mid.1⟩

namespace UpSpace

section Preorder

variable {X : Type u} [Preorder X]

/-- The topological interior operator `C.interiorUpset` on `Upset X` satisfies the interior
operator axioms `(I_1)`–`(I_4)`. -/
theorem isInteriorOperator_interiorUpset (C : UpSpace X) :
    IsInteriorOperator C.interiorUpset := by
  rw [isInteriorOperator_iff]
  refine ⟨C.interiorUpset_le_self, fun a => ?_, C.interiorUpset_inf, C.interiorUpset_top⟩
  rw [C.interiorUpset_idem]

/-- `C.interiorUpset` is a positive interior operator on `(X, ≤)`. -/
theorem isPositiveInteriorOperator_interiorUpset (C : UpSpace X) :
    IsPositiveInteriorOperator C.interiorUpset :=
  isPositiveInteriorOperator_iff.mpr C.isInteriorOperator_interiorUpset

/-- Interior preorder frame `(X, ≤, i_τ)` induced by an up-space `C = (X, ≤, τ)`. -/
def toInteriorPreorderFrame (C : UpSpace X) : InteriorPreorderFrame X where
  interiorOp := C.interiorUpset
  isInterior := by exact C.isPositiveInteriorOperator_interiorUpset

/-- The interior operator of `C.toInteriorPreorderFrame` is `C.interiorUpset`. -/
@[simp, grind =]
theorem toInteriorPreorderFrame_interiorOp (C : UpSpace X) :
    C.toInteriorPreorderFrame.interiorOp = C.interiorUpset :=
  rfl

end Preorder

end UpSpace

/-- Round-trip identity `ψ(φ(F)) = F`: converting an interior preorder frame `F` to its induced
up-space and back recovers `F`. -/
@[simp, grind =]
theorem toInteriorPreorderFrame_toUpSpace {X : Type u} [Preorder X]
    (F : InteriorPreorderFrame X) :
    F.toUpSpace.toInteriorPreorderFrame = F := by
  ext b x
  simp

/-- Round-trip identity `φ(ψ(C)) = C`: converting an up-space `C` to its topological interior
preorder frame and back recovers `C`. -/
@[simp, grind =]
theorem toUpSpace_toInteriorPreorderFrame {X : Type u} [Preorder X] (C : UpSpace X) :
    C.toInteriorPreorderFrame.toUpSpace = C := by
  rw [UpSpace.ext_isOpen]
  intro s
  rw [InteriorPreorderFrame.isOpen_toUpSpace_iff]
  refine ⟨?_, fun hs => ?_⟩
  · rintro ⟨a, rfl, ha⟩
    exact C.interiorUpset_eq_self_iff_isOpen.mp ha
  · refine ⟨Upset.ofSet s hs.isUpperSet, Upset.toSet_ofSet s hs.isUpperSet, ?_⟩
    rw [UpSpace.toInteriorPreorderFrame_interiorOp, C.interiorUpset_eq_self_iff_isOpen,
      Upset.toSet_ofSet]
    exact hs

/-- Canonical fiberwise bijection between interior preorder frames and up-spaces on `(X, ≤)`. -/
def interiorPreorderFrameEquivUpSpace (X : Type u) [Preorder X] :
    InteriorPreorderFrame X ≃ UpSpace X where
  toFun := InteriorPreorderFrame.toUpSpace
  invFun := UpSpace.toInteriorPreorderFrame
  left_inv := toInteriorPreorderFrame_toUpSpace
  right_inv := toUpSpace_toInteriorPreorderFrame

/-- Forward evaluation of `interiorPreorderFrameEquivUpSpace`. -/
@[simp, grind =]
theorem interiorPreorderFrameEquivUpSpace_apply {X : Type u} [Preorder X]
    (F : InteriorPreorderFrame X) :
    interiorPreorderFrameEquivUpSpace X F = F.toUpSpace :=
  rfl

/-- Inverse evaluation of `interiorPreorderFrameEquivUpSpace`. -/
@[simp, grind =]
theorem interiorPreorderFrameEquivUpSpace_symm_apply {X : Type u} [Preorder X]
    (C : UpSpace X) :
    (interiorPreorderFrameEquivUpSpace X).symm C = C.toInteriorPreorderFrame :=
  rfl

/-- `InteriorPreorderFrame.toUpSpace` is bijective on any preordered set `X`. -/
theorem bijective_toUpSpace (X : Type u) [Preorder X] :
    Function.Bijective (InteriorPreorderFrame.toUpSpace (X := X)) :=
  (interiorPreorderFrameEquivUpSpace X).bijective

/-- `UpSpace.toInteriorPreorderFrame` is bijective on any preordered set `X`. -/
theorem UpSpace.bijective_toInteriorPreorderFrame (X : Type u) [Preorder X] :
    Function.Bijective (UpSpace.toInteriorPreorderFrame (X := X)) :=
  (interiorPreorderFrameEquivUpSpace X).symm.bijective

/-- Class-level equivalence across all preordered sets `(X, ≤)` in `Type u` between bundled
interior preorder frames `(X, ≤, i)` and bundled up-spaces `(X, ≤, τ)`. -/
def sigmaInteriorPreorderFrameEquivUpSpace :
    (Σ (X : Type u) (_ : Preorder X), InteriorPreorderFrame X) ≃
      (Σ (X : Type u) (_ : Preorder X), UpSpace X) where
  toFun := fun ⟨X, inst, F⟩ => ⟨X, inst, @InteriorPreorderFrame.toUpSpace X inst F⟩
  invFun := fun ⟨X, inst, C⟩ => ⟨X, inst, @UpSpace.toInteriorPreorderFrame X inst C⟩
  left_inv := fun ⟨X, inst, F⟩ => by
    simp [@toInteriorPreorderFrame_toUpSpace X inst F]
  right_inv := fun ⟨X, inst, C⟩ => by
    simp [@toUpSpace_toInteriorPreorderFrame X inst C]

/-- Forward evaluation of `sigmaInteriorPreorderFrameEquivUpSpace`. -/
@[simp, grind =]
theorem sigmaInteriorPreorderFrameEquivUpSpace_apply (X : Type u) (inst : Preorder X)
    (F : @InteriorPreorderFrame X inst) :
    sigmaInteriorPreorderFrameEquivUpSpace ⟨X, inst, F⟩ =
      ⟨X, inst, @InteriorPreorderFrame.toUpSpace X inst F⟩ :=
  rfl

/-- Inverse evaluation of `sigmaInteriorPreorderFrameEquivUpSpace`. -/
@[simp, grind =]
theorem sigmaInteriorPreorderFrameEquivUpSpace_symm_apply (X : Type u) (inst : Preorder X)
    (C : @UpSpace X inst) :
    sigmaInteriorPreorderFrameEquivUpSpace.symm ⟨X, inst, C⟩ =
      ⟨X, inst, @UpSpace.toInteriorPreorderFrame X inst C⟩ :=
  rfl

/-- The global map `(X, ≤, i) ↦ (X, ≤, τ_i)` on `Sigma`-bundled frames is bijective. -/
theorem bijective_sigmaToUpSpace :
    Function.Bijective (sigmaInteriorPreorderFrameEquivUpSpace.{u} :
      (Σ (X : Type u) (_ : Preorder X), InteriorPreorderFrame X) →
        (Σ (X : Type u) (_ : Preorder X), UpSpace X)) :=
  sigmaInteriorPreorderFrameEquivUpSpace.bijective

/-! ### Semantic Coincidence, Soundness, and Completeness for Up-Spaces -/

/-- Formula valuation on an interior preorder frame `F` coincides identically with formula
valuation on its induced up-space `F.toUpSpace`. -/
theorem evalInterior_eq_evalUp {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (A : Formula P) :
    evalInterior F v A = evalUp F.toUpSpace v A := by
  induction A with
  | var p => rfl
  | bot => rfl
  | or B D ihB ihD => simp [ihB, ihD]
  | and B D ihB ihD => simp [ihB, ihD]
  | imp B D ihB ihD => simp [ihB, ihD]
  | box B ihB => simp [ihB]

/-- Formula valuation on an up-space `C` coincides identically with formula valuation on its
induced interior preorder frame `C.toInteriorPreorderFrame`. -/
theorem evalUp_eq_evalInterior {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (A : Formula P) :
    evalUp C v A = evalInterior C.toInteriorPreorderFrame v A := by
  rw [evalInterior_eq_evalUp, toUpSpace_toInteriorPreorderFrame]

/-- Worldwise forcing on `F` coincides with worldwise forcing on `F.toUpSpace`. -/
theorem forcesInterior_iff_forcesUp {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesInterior F v x A ↔ ForcesUp F.toUpSpace v x A := by
  simp [evalInterior_eq_evalUp]

/-- Worldwise forcing on `C` coincides with worldwise forcing on `C.toInteriorPreorderFrame`. -/
theorem forcesUp_iff_forcesInterior {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesUp C v x A ↔ ForcesInterior C.toInteriorPreorderFrame v x A := by
  simp [evalUp_eq_evalInterior]

/-- Set-level worldwise forcing on `F` coincides with set-level worldwise forcing on
`F.toUpSpace`. -/
theorem forcesSetInterior_iff_forcesSetUp {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X) (Γ : Set (Formula P)) :
    ForcesSetInterior F v x Γ ↔ ForcesSetUp F.toUpSpace v x Γ := by
  simp only [forcesSetInterior_iff, forcesSetUp_iff, forcesInterior_iff_forcesUp]

/-- Set-level worldwise forcing on `C` coincides with set-level worldwise forcing on
`C.toInteriorPreorderFrame`. -/
theorem forcesSetUp_iff_forcesSetInterior {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (v : P → Upset X) (x : X) (Γ : Set (Formula P)) :
    ForcesSetUp C v x Γ ↔ ForcesSetInterior C.toInteriorPreorderFrame v x Γ := by
  simp only [forcesSetUp_iff, forcesSetInterior_iff, forcesUp_iff_forcesInterior]

/-- Frame validity on an interior preorder frame `F` is equivalent to frame validity on
`F.toUpSpace`. -/
theorem validOnInteriorFrame_iff_validOnUpSpace {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (A : Formula P) :
    ValidOnInteriorFrame F A ↔ ValidOnUpSpace F.toUpSpace A := by
  simp only [validOnInteriorFrame_iff, validOnUpSpace_iff_evalUp_eq_top, evalInterior_eq_evalUp]

/-- Frame validity on an up-space `C` is equivalent to frame validity on
`C.toInteriorPreorderFrame`. -/
theorem validOnUpSpace_iff_validOnInteriorFrame {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (A : Formula P) :
    ValidOnUpSpace C A ↔ ValidOnInteriorFrame C.toInteriorPreorderFrame A := by
  simp only [validOnUpSpace_iff_evalUp_eq_top, validOnInteriorFrame_iff, evalUp_eq_evalInterior]

/-- `i`-semantic consequence `Γ ⊩_i A` and worldwise up-semantic consequence `Γ ⊩_T A` coincide
unconditionally over any propositional variable type `P`. -/
theorem interiorEntails_iff_upEntails {P : Type u} {Γ : Set (Formula P)} {A : Formula P} :
    InteriorEntails Γ A ↔ UpEntails Γ A := by
  rw [interiorEntails_iff, upEntails_iff]
  refine ⟨fun hInt X _ C v x hΓ => ?_, fun hUp X _ F v x hΓ => ?_⟩
  · rw [forcesUp_iff_forcesInterior]
    exact hInt X C.toInteriorPreorderFrame v x
      ((forcesSetUp_iff_forcesSetInterior C v x Γ).mp hΓ)
  · rw [forcesInterior_iff_forcesUp]
    exact hUp X F.toUpSpace v x ((forcesSetInterior_iff_forcesSetUp F v x Γ).mp hΓ)

/-- Universe-polymorphic local soundness of `Derivable` with respect to up-spaces. -/
theorem ForcesUp.of_derivable {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) {Γ : Set (Formula P)} {A : Formula P} (hDer : Derivable Γ A)
    {v : P → Upset X} {x : X} (hΓ : ForcesSetUp C v x Γ) :
    ForcesUp C v x A := by
  rw [forcesUp_iff_forcesInterior]
  exact ForcesInterior.of_derivable C.toInteriorPreorderFrame hDer
    ((forcesSetUp_iff_forcesSetInterior C v x Γ).mp hΓ)

/-- Soundness of `iS4h` with respect to worldwise up-semantic consequence over arbitrary `P`. -/
theorem soundness_upSpace {P : Type u} {Γ : Set (Formula P)} {A : Formula P}
    (hDer : Derivable Γ A) : UpEntails Γ A :=
  interiorEntails_iff_upEntails.mp (soundness_interior hDer)

/-- Soundness of `iS4h` with respect to global up-semantic consequence over arbitrary `P`. -/
theorem soundness_globalUpSpace {P : Type u} {Γ : Set (Formula P)} {A : Formula P}
    (hDer : Derivable Γ A) : GlobalUpEntails Γ A :=
  (soundness_upSpace hDer).toGlobalUpEntails

/-- Strong completeness of `iS4h` with respect to worldwise up-semantic consequence over an
infinite supply of propositional variables. -/
theorem completeness_upSpace {P : Type u} [Infinite P] {Γ : Set (Formula P)} {A : Formula P}
    (hEnt : UpEntails Γ A) : Derivable Γ A :=
  completeness_interior (interiorEntails_iff_upEntails.mpr hEnt)

/-- Soundness and strong completeness of `iS4h` with respect to worldwise up-semantic consequence:
`Derivable Γ A ↔ UpEntails Γ A`. -/
theorem derivable_iff_upEntails {P : Type u} [Infinite P] {Γ : Set (Formula P)}
    {A : Formula P} : Derivable Γ A ↔ UpEntails Γ A :=
  derivable_iff_interiorEntails.trans interiorEntails_iff_upEntails

/-- Combined soundness and strong completeness chain
`(Derivable Γ A ↔ InteriorEntails Γ A) ∧ (InteriorEntails Γ A ↔ UpEntails Γ A)` over an infinite
supply of propositional variables. -/
theorem soundness_and_completeness_upSpace {P : Type u} [Infinite P] {Γ : Set (Formula P)}
    {A : Formula P} :
    (Derivable Γ A ↔ InteriorEntails Γ A) ∧ (InteriorEntails Γ A ↔ UpEntails Γ A) :=
  ⟨derivable_iff_interiorEntails, interiorEntails_iff_upEntails⟩

/-- Unconditional specialization of `derivable_iff_upEntails` to `Formula ℕ`. -/
theorem derivable_iff_upEntails_nat (Γ : Set (Formula ℕ)) (A : Formula ℕ) :
    Derivable Γ A ↔ UpEntails Γ A :=
  derivable_iff_upEntails

/-- Unconditional specialization of `soundness_and_completeness_upSpace` to `Formula ℕ`. -/
theorem soundness_and_completeness_upSpace_nat (Γ : Set (Formula ℕ)) (A : Formula ℕ) :
    (Derivable Γ A ↔ InteriorEntails Γ A) ∧ (InteriorEntails Γ A ↔ UpEntails Γ A) :=
  soundness_and_completeness_upSpace

/-- On the empty context `∅`, derivability in `iS4h` is equivalent to global up-semantic
consequence `GlobalUpEntails ∅ A` over an infinite supply of propositional variables. -/
theorem derivable_empty_iff_globalUpEntails {P : Type u} [Infinite P] {A : Formula P} :
    Derivable (∅ : Set (Formula P)) A ↔ GlobalUpEntails ∅ A :=
  derivable_iff_upEntails.trans upEntails_empty_iff_globalUpEntails_empty

/-- Unconditional specialization of `derivable_empty_iff_globalUpEntails` to `Formula ℕ`. -/
theorem derivable_empty_iff_globalUpEntails_nat (A : Formula ℕ) :
    Derivable (∅ : Set (Formula ℕ)) A ↔ GlobalUpEntails ∅ A :=
  derivable_empty_iff_globalUpEntails

/-! ### Counterexample Separating Global and Local Up-Semantic Consequence on Nonempty Contexts -/

/-- Under model-global up-semantic consequence `GlobalUpEntails`, `{p}` entails `□p` for every
propositional variable `p`, because `V(p) = ⊤` implies `V(□p) = ⊤° = ⊤`. -/
theorem globalUpEntails_box_var {P : Type u} (p : P) :
    GlobalUpEntails {Formula.var p} (.box (.var p)) := by
  intro X _ C v hΓ
  have hp : evalUp C v (.var p) = ⊤ :=
    modelsUpFormula_iff.mp (modelsUpSet_singleton_iff.mp hΓ)
  rw [modelsUpFormula_iff, evalUp_box, hp, C.interiorUpset_top]

/-- Under worldwise up-semantic consequence `UpEntails`, `{p₀}` does not entail `□p₀` on
`Formula ℕ`, witnessed by the two-element chain `Fin 2` equipped with the indiscrete topology
`⊤ : TopologicalSpace (Fin 2)` and valuation `v(_) = {1}` at world `1`. -/
theorem not_upEntails_box_var_nat :
    ¬ UpEntails {Formula.var (0 : ℕ)} (.box (.var 0)) := by
  intro hEnt
  have hIndiscreteUpper : IsUpsetTopology (⊤ : TopologicalSpace (Fin 2)) := by
    intro s hs
    rcases (TopologicalSpace.isOpen_top_iff s).mp hs with rfl | rfl
    · exact isUpperSet_empty
    · exact isUpperSet_univ
  let C : UpSpace (Fin 2) := ⟨⊤, hIndiscreteUpper⟩
  let u : Upset (Fin 2) :=
    Upset.ofSet {x : Fin 2 | (1 : Fin 2) ≤ x} (fun _ _ h₁ h₂ => le_trans h₂ h₁)
  have hu : u.toSet = {x : Fin 2 | (1 : Fin 2) ≤ x} := Upset.toSet_ofSet _ _
  let v : ℕ → Upset (Fin 2) := fun _ => u
  have hForcesHyp : ForcesSetUp C v (1 : Fin 2) {Formula.var (0 : ℕ)} := by
    intro B hB
    rcases Set.mem_singleton_iff.mp hB with rfl
    change (1 : Fin 2) ∈ u.toSet
    rw [hu, Set.mem_ofPred_eq]
  have hForcesBox : ForcesUp C v (1 : Fin 2) (.box (.var 0)) :=
    hEnt (Fin 2) C v (1 : Fin 2) hForcesHyp
  rw [forcesUp_iff, toSet_evalUp_box, C.mem_interiorSet_iff] at hForcesBox
  rcases hForcesBox with ⟨a, haOpen, haSub, h1a⟩
  rcases (TopologicalSpace.isOpen_top_iff a).mp haOpen with rfl | rfl
  · exact h1a
  · have h0u : (0 : Fin 2) ∈ u.toSet := haSub (Set.mem_univ 0)
    rw [hu, Set.mem_ofPred_eq] at h0u
    exact absurd h0u (by decide)

/-- Separating counterexample on `Formula ℕ`: `{p₀}` globally up-entails `□p₀`
(`GlobalUpEntails`), whereas `{p₀}` neither `i`-semantically entails `□p₀` (`¬ InteriorEntails`)
nor syntactically derives `□p₀` in `iS4h` (`¬ Derivable`). -/
theorem globalUpEntails_box_var_and_not_interiorEntails_nat :
    GlobalUpEntails {Formula.var (0 : ℕ)} (.box (.var 0)) ∧
      ¬ InteriorEntails {Formula.var (0 : ℕ)} (.box (.var 0)) ∧
      ¬ Derivable {Formula.var (0 : ℕ)} (.box (.var 0)) :=
  ⟨globalUpEntails_box_var 0,
    fun hInt => not_upEntails_box_var_nat (interiorEntails_iff_upEntails.mp hInt),
    fun hDer => not_upEntails_box_var_nat (soundness_upSpace hDer)⟩

end Papers.arxiv_2608_18947
