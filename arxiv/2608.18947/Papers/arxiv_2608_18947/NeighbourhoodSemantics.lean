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

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2608_18947.InteriorSemantics
import Mathlib.Data.Fintype.EquivFin

/-!
# Neighbourhood Spaces, Coherent Translations, and Completeness for `iS4h`

This module formalizes Section 5 of Andrade and Fajardo (`arXiv:2608.18947v1`), developing
monotone neighbourhood spaces on preordered sets, the induced neighbourhood operator `i_N` on
arbitrary subsets and on the Heyting algebra of upsets `μ(X)`, worldwise forcing and single-space
semantic consequence, filtered neighbourhood spaces and modal axiom correspondence for `(K)`,
`(T)`, and `(4)`, coherent neighbourhood spaces, mutually inverse translations between interior
preorder frames and coherent neighbourhood spaces, coincidence of semantic valuations, and full
soundness and strong completeness of the `iS4h` calculus with respect to coherent neighbourhood
semantics under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.18947».NeighbourhoodSpace`: monotone neighbourhood space `(X, ≤, N)`
  assigning a family of upsets `nbhd x : Set (Upset X)` to each point `x : X` with
  `x ≤ y → nbhd x ⊆ nbhd y`, together with `NeighbourhoodSpace.rawInteriorOp` on `Set X` and
  `NeighbourhoodSpace.interiorOp` on `Upset X`.
* `Papers.«arxiv-2608.18947».evalNeighbourhood`, `Papers.«arxiv-2608.18947».ForcesNeighbourhood`,
  `Papers.«arxiv-2608.18947».ForcesSetNeighbourhood`,
  `Papers.«arxiv-2608.18947».ValidOnNeighbourhoodSpace`, and
  `Papers.«arxiv-2608.18947».NeighbourhoodSpaceEntails`: recursive upset valuation, worldwise
  forcing `M, x ⊩ A`, space validity, and single-space semantic consequence `Γ ⊩_S A`.
* `Papers.«arxiv-2608.18947».NeighbourhoodSpace.IsFiltered`,
  `Papers.«arxiv-2608.18947».NeighbourhoodSpace.isFiltered_iff_interiorOp_inf`,
  `Papers.«arxiv-2608.18947».NeighbourhoodSpace.IsFiltered.monotone_interiorOp`,
  `Papers.«arxiv-2608.18947».NeighbourhoodSpace.IsFiltered.validOnNeighbourhoodSpace_axiomK`,
  `Papers.«arxiv-2608.18947».validOnNeighbourhoodSpace_axiomT_iff`,
  `Papers.«arxiv-2608.18947».validOnNeighbourhoodSpace_axiomFour_iff`, and
  `Papers.«arxiv-2608.18947».validOnNeighbourhoodSpace_box_bot_imp_iff`: filtered neighbourhood
  spaces (`(I_3)`) and sharp modal correspondence laws for `(K)`, `(T) ↔ (I_1)`, `(4) ↔ (I_2)`,
  and `□(⊥ → p) ↔ (I_4)`.
* `Papers.«arxiv-2608.18947».IsPropositionalAxiom.validOnNeighbourhoodSpace`: validity of all
  intuitionistic propositional axioms `A_1`–`A_9` on arbitrary (not necessarily filtered or
  coherent) neighbourhood spaces via coincidence of box-free formula evaluation.
* `Papers.«arxiv-2608.18947».NeighbourhoodSpace.IsLiteralCoherent`,
  `Papers.«arxiv-2608.18947».NeighbourhoodSpace.IsCoherent`, and
  `Papers.«arxiv-2608.18947».CoherentNeighbourhoodSpace`: literal three-condition coherence
  (`(I_1)`–`(I_3)`), repaired unit-preserving coherence (`(I_1)`–`(I_4)`, proved equivalent to
  `IsInteriorOperator S.interiorOp` in `NeighbourhoodSpace.isCoherent_iff_isInteriorOperator`),
  and bundled coherent neighbourhood spaces instantiated on the non-Boolean, non-identity
  three-element chain benchmark `fin3CoherentNeighbourhoodSpace`.
* `Papers.«arxiv-2608.18947».InteriorPreorderFrame.toCoherentNeighbourhoodSpace`,
  `Papers.«arxiv-2608.18947».CoherentNeighbourhoodSpace.toInteriorPreorderFrame`,
  `Papers.«arxiv-2608.18947».interiorPreorderFrameEquivCoherentNeighbourhoodSpace`, and
  `Papers.«arxiv-2608.18947».sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace`: mutually
  inverse translations `σ` and `γ` establishing fiberwise and global `Sigma`-level bijections
  between interior preorder frames and coherent neighbourhood spaces.
* `Papers.«arxiv-2608.18947».evalInterior_eq_evalNeighbourhood`,
  `Papers.«arxiv-2608.18947».CoherentNeighbourhoodEntails`,
  `Papers.«arxiv-2608.18947».interiorEntails_iff_coherentNeighbourhoodEntails`,
  `Papers.«arxiv-2608.18947».derivable_iff_coherentNeighbourhoodEntails`, and
  `Papers.«arxiv-2608.18947».soundness_and_completeness_coherentNeighbourhood`: semantic valuation
  coincidence and soundness and strong completeness of `iS4h` for coherent neighbourhood spaces.

## Source correspondence

* Section 5 (`neighbourhood.tex`, lines 83–277):
  * Definition 5.1 (`\label{vizinhanca}`, `neighbourhood.tex`, lines 87–95):
    `NeighbourhoodSpace`
  * Definition 5.2 (`\label{neighbourhoodmodels}`, `neighbourhood.tex`, lines 97–100) and
    Remark 5.3 (`neighbourhood.tex`, lines 102–104):
    `NeighbourhoodSpace.rawInteriorOp`, `NeighbourhoodSpace.isUpperSet_rawInteriorOp`,
    `NeighbourhoodSpace.interiorOp`, `NeighbourhoodSpace.mem_toSet_interiorOp_iff`,
    `NeighbourhoodSpace.toSet_interiorOp_eq_rawInteriorOp`, `evalNeighbourhood`,
    `ForcesNeighbourhood`, `ForcesSetNeighbourhood`, `ValidOnNeighbourhoodSpace`
  * Definition 5.4 (`neighbourhood.tex`, lines 110–114):
    `NeighbourhoodSpaceEntails`
  * Definition 5.5 (`neighbourhood.tex`, lines 136–140):
    `NeighbourhoodSpace.IsFiltered`, `NeighbourhoodSpace.isFiltered_iff_interiorOp_inf`
  * Proposition 5.6 (`\label{Prop 6.4.6}`, `neighbourhood.tex`, lines 151–206):
    `NeighbourhoodSpace.IsFiltered.monotone_interiorOp`,
    `NeighbourhoodSpace.IsFiltered.validOnNeighbourhoodSpace_box_imp`,
    `NeighbourhoodSpace.IsFiltered.validOnNeighbourhoodSpace_axiomK`,
    `validOnNeighbourhoodSpace_axiomT_iff`,
    `validOnNeighbourhoodSpace_axiomFour_iff`,
    `NeighbourhoodSpace.IsFiltered.modal_axiom_correspondence`
  * Definition 5.7 (`neighbourhood.tex`, lines 209–211):
    `NeighbourhoodSpace.IsLiteralCoherent`, `NeighbourhoodSpace.IsCoherent`,
    `NeighbourhoodSpace.isCoherent_iff_isInteriorOperator`, `CoherentNeighbourhoodSpace`
  * Remark 5.8 (`\label{Obs 6.4.8}`, `neighbourhood.tex`, lines 212–214):
    `NeighbourhoodSpace.IsFiltered.isLiteralCoherent_iff_valid_axiomFour_and_axiomT`
  * Remark 5.9 (`neighbourhood.tex`, lines 215–217):
    `Formula.IsBoxFree`, `evalNeighbourhood_eq_evalInterior_of_isBoxFree`,
    `IsPropositionalAxiom.validOnNeighbourhoodSpace`
  * Lemma 5.10 (`\label{lema:coherent}`, `neighbourhood.tex`, lines 221–227):
    `InteriorPreorderFrame.toNeighbourhoodSpace`,
    `InteriorPreorderFrame.toCoherentNeighbourhoodSpace`, `fin3CoherentNeighbourhoodSpace`
  * Lemma 5.11 (`neighbourhood.tex`, lines 229–234):
    `CoherentNeighbourhoodSpace.toInteriorPreorderFrame`
  * Theorem 5.12 (`\label{Teo 6.4.13}`, `neighbourhood.tex`, lines 237–260):
    `toInteriorPreorderFrame_toCoherentNeighbourhoodSpace`,
    `toCoherentNeighbourhoodSpace_toInteriorPreorderFrame`,
    `interiorPreorderFrameEquivCoherentNeighbourhoodSpace`,
    `sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace`
  * Corollary 5.13 (`\label{Cor 6.4.14}`, `neighbourhood.tex`, lines 263–268):
    `evalInterior_eq_evalNeighbourhood`, `evalNeighbourhood_eq_evalInterior`,
    `forcesInterior_iff_forcesNeighbourhood`,
    `validOnInteriorFrame_iff_validOnCoherentNeighbourhoodSpace`
  * Corollary 5.14 (`neighbourhood.tex`, lines 270–277):
    `CoherentNeighbourhoodEntails`, `interiorEntails_iff_coherentNeighbourhoodEntails`,
    `derivable_iff_coherentNeighbourhoodEntails`,
    `soundness_and_completeness_coherentNeighbourhood`,
    `derivable_iff_coherentNeighbourhoodEntails_nat`
-/

@[expose] public section

namespace Papers.arxiv_2608_18947

universe u v w

/-! ### Monotone Neighbourhood Spaces and the Induced Operator `i_N` -/

/-- A neighbourhood space `(X, ≤, N)` on a preordered set `X` assigns to each world `x : X` a
collection `nbhd x` of upsets in `Upset X` monotonely with respect to the preorder (`x ≤ y`
implies `nbhd x ⊆ nbhd y`). -/
@[ext]
structure NeighbourhoodSpace (X : Type u) [Preorder X] : Type u where
  /-- Pointwise neighbourhood collection `N_x ⊆ μ(X)` assigned to `x : X`. -/
  nbhd : X → Set (Upset X)
  /-- Upward monotonicity `x ≤ y → N_x ⊆ N_y` along the preorder on `X`. -/
  mono : Monotone nbhd

namespace NeighbourhoodSpace

section Preorder

variable {X : Type u} [Preorder X]

/-- Upward persistence of neighbourhood membership `a ∈ N_x → a ∈ N_y` along `x ≤ y`. -/
theorem mem_nbhd_of_le (S : NeighbourhoodSpace X) {x y : X} {a : Upset X} (hxy : x ≤ y)
    (hx : a ∈ S.nbhd x) : a ∈ S.nbhd y :=
  S.mono hxy hx

/-- Subset-level neighbourhood operator `i_N(U) = {x ∈ X | U ∈ N_x}` for an arbitrary subset
`U : Set X`, holding at `x` precisely when `U` is the underlying set of an upset `a ∈ S.nbhd x`. -/
def rawInteriorOp (S : NeighbourhoodSpace X) (U : Set X) : Set X :=
  {x : X | ∃ a : Upset X, a.toSet = U ∧ a ∈ S.nbhd x}

/-- Unfolding equation for `NeighbourhoodSpace.rawInteriorOp`. -/
theorem rawInteriorOp_def (S : NeighbourhoodSpace X) (U : Set X) :
    S.rawInteriorOp U = {x : X | ∃ a : Upset X, a.toSet = U ∧ a ∈ S.nbhd x} := rfl

/-- Pointwise membership characterization of `S.rawInteriorOp U`. -/
@[simp, grind =]
theorem mem_rawInteriorOp_iff {S : NeighbourhoodSpace X} {U : Set X} {x : X} :
    x ∈ S.rawInteriorOp U ↔ ∃ a : Upset X, a.toSet = U ∧ a ∈ S.nbhd x := Iff.rfl

/-- For every subset `U : Set X`, `S.rawInteriorOp U` is upward closed with respect to `≤`. -/
theorem isUpperSet_rawInteriorOp (S : NeighbourhoodSpace X) (U : Set X) :
    IsUpperSet (S.rawInteriorOp U) := by
  rintro x y hxy ⟨a, rfl, hx⟩
  exact ⟨a, rfl, S.mono hxy hx⟩

/-- If `U : Set X` is not upward closed, then no upset represents `U`, so `S.rawInteriorOp U = ∅`.
-/
theorem rawInteriorOp_eq_empty_of_not_isUpperSet (S : NeighbourhoodSpace X) {U : Set X}
    (hU : ¬ IsUpperSet U) : S.rawInteriorOp U = ∅ := by
  ext x
  simp only [mem_rawInteriorOp_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, rfl, -⟩
  exact hU a.isUpperSet_toSet

/-- Induced upset operator `i_N : Upset X → Upset X` sending an upset `a` to the upset
`{x : X | a ∈ S.nbhd x}`. -/
def interiorOp (S : NeighbourhoodSpace X) (a : Upset X) : Upset X :=
  Upset.ofSet {x : X | a ∈ S.nbhd x} (fun _ _ hxy hx => S.mono hxy hx)

/-- Unfolding equation for `NeighbourhoodSpace.interiorOp`. -/
theorem interiorOp_def (S : NeighbourhoodSpace X) (a : Upset X) :
    S.interiorOp a = Upset.ofSet {x : X | a ∈ S.nbhd x} (fun _ _ hxy hx => S.mono hxy hx) := rfl

/-- Underlying set of `S.interiorOp a`. -/
theorem toSet_interiorOp (S : NeighbourhoodSpace X) (a : Upset X) :
    (S.interiorOp a).toSet = {x : X | a ∈ S.nbhd x} := rfl

/-- Pointwise membership characterization of `(S.interiorOp a).toSet`: `x ∈ i_N(a)` holds if and
only if `a ∈ N_x`. -/
@[simp, grind =]
theorem mem_toSet_interiorOp_iff {S : NeighbourhoodSpace X} {a : Upset X} {x : X} :
    x ∈ (S.interiorOp a).toSet ↔ a ∈ S.nbhd x := Iff.rfl

/-- On any upset `a : Upset X`, the upset restriction `S.interiorOp a` agrees setwise with the
subset-level operator `S.rawInteriorOp a.toSet`. -/
theorem toSet_interiorOp_eq_rawInteriorOp (S : NeighbourhoodSpace X) (a : Upset X) :
    (S.interiorOp a).toSet = S.rawInteriorOp a.toSet := by
  ext x
  simp only [mem_toSet_interiorOp_iff, mem_rawInteriorOp_iff, Upset.toSet_inj]
  exact ⟨fun hx => ⟨a, rfl, hx⟩, fun ⟨b, hb, hx⟩ => hb ▸ hx⟩

/-- Top preservation `S.interiorOp ⊤ = ⊤` holds if and only if the unit upset `⊤` belongs to
`S.nbhd x` at every point `x : X`. -/
theorem interiorOp_top_eq_top_iff_forall_top_mem_nbhd {S : NeighbourhoodSpace X} :
    S.interiorOp ⊤ = ⊤ ↔ ∀ x : X, (⊤ : Upset X) ∈ S.nbhd x := by
  rw [Upset.eq_top_iff_toSet_eq_univ, Set.eq_univ_iff_forall]
  simp

end Preorder

end NeighbourhoodSpace

/-! ### Neighbourhood Valuation, Worldwise Forcing, and `S`-Semantic Consequence -/

/-- Recursive extension `V : Formula P → Upset X` of a propositional upset valuation
`v : P → Upset X` on a neighbourhood space `S : NeighbourhoodSpace X`. -/
def evalNeighbourhood {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) : Formula P → Upset X
  | .var p => v p
  | .bot => ⊥
  | .or A B => evalNeighbourhood S v A ⊔ evalNeighbourhood S v B
  | .and A B => evalNeighbourhood S v A ⊓ evalNeighbourhood S v B
  | .imp A B => evalNeighbourhood S v A ⇨ evalNeighbourhood S v B
  | .box A => S.interiorOp (evalNeighbourhood S v A)

/-- Structural unfolding equation for `evalNeighbourhood` across all formula constructors. -/
theorem evalNeighbourhood_def {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (A : Formula P) :
    evalNeighbourhood S v A =
      match A with
      | .var p => v p
      | .bot => ⊥
      | .or B C => evalNeighbourhood S v B ⊔ evalNeighbourhood S v C
      | .and B C => evalNeighbourhood S v B ⊓ evalNeighbourhood S v C
      | .imp B C => evalNeighbourhood S v B ⇨ evalNeighbourhood S v C
      | .box B => S.interiorOp (evalNeighbourhood S v B) := by
  cases A <;> rfl

/-- `evalNeighbourhood` on a propositional variable returns its assigned upset. -/
@[simp, grind =]
theorem evalNeighbourhood_var {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (p : P) : evalNeighbourhood S v (.var p) = v p := rfl

/-- `evalNeighbourhood` maps `⊥` to the bottom upset `⊥`. -/
@[simp, grind =]
theorem evalNeighbourhood_bot {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) : evalNeighbourhood S v (.bot : Formula P) = ⊥ := rfl

/-- `evalNeighbourhood` maps disjunction `A ∨ B` to join `⊔` in `Upset X`. -/
@[simp, grind =]
theorem evalNeighbourhood_or {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalNeighbourhood S v (A.or B) = evalNeighbourhood S v A ⊔ evalNeighbourhood S v B := rfl

/-- `evalNeighbourhood` maps conjunction `A ∧ B` to meet `⊓` in `Upset X`. -/
@[simp, grind =]
theorem evalNeighbourhood_and {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalNeighbourhood S v (A.and B) = evalNeighbourhood S v A ⊓ evalNeighbourhood S v B := rfl

/-- `evalNeighbourhood` maps implication `A → B` to Heyting implication `⇨` in `Upset X`. -/
@[simp, grind =]
theorem evalNeighbourhood_imp {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalNeighbourhood S v (A.imp B) = evalNeighbourhood S v A ⇨ evalNeighbourhood S v B := rfl

/-- `evalNeighbourhood` maps `□A` to `S.interiorOp (evalNeighbourhood S v A)`. -/
@[simp, grind =]
theorem evalNeighbourhood_box {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (A : Formula P) :
    evalNeighbourhood S v A.box = S.interiorOp (evalNeighbourhood S v A) := rfl

/-- `evalNeighbourhood` maps derived `⊤` (`⊥ → ⊥`) to `⊤ : Upset X`. -/
@[simp, grind =]
theorem evalNeighbourhood_top {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) : evalNeighbourhood S v (Formula.top : Formula P) = ⊤ := by
  simp [Formula.top_def]

/-- `evalNeighbourhood` maps derived negation `¬A` to `(evalNeighbourhood S v A)ᶜ`. -/
@[simp, grind =]
theorem evalNeighbourhood_neg {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (A : Formula P) :
    evalNeighbourhood S v A.neg = (evalNeighbourhood S v A)ᶜ := by
  simp [Formula.neg_def]

/-- `evalNeighbourhood` maps derived bi-implication `A ↔ B` to the meet of Heyting implications. -/
@[simp, grind =]
theorem evalNeighbourhood_iff {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (A B : Formula P) :
    evalNeighbourhood S v (A.iff B) =
      (evalNeighbourhood S v A ⇨ evalNeighbourhood S v B) ⊓
        (evalNeighbourhood S v B ⇨ evalNeighbourhood S v A) := by
  simp [Formula.iff_def]

/-- Set-level modal clause for `evalNeighbourhood` in terms of `S.rawInteriorOp`:
`V(□A) = i_N(V(A))`. -/
theorem toSet_evalNeighbourhood_box_eq_rawInteriorOp {P : Type u} {X : Type w} [Preorder X]
    (S : NeighbourhoodSpace X) (v : P → Upset X) (A : Formula P) :
    (evalNeighbourhood S v A.box).toSet = S.rawInteriorOp (evalNeighbourhood S v A).toSet :=
  S.toSet_interiorOp_eq_rawInteriorOp (evalNeighbourhood S v A)

/-- Semantic substitution lemma on neighbourhood spaces: evaluating `A.subst σ` under `v` coincides
with evaluating `A` under `fun p => evalNeighbourhood S v (σ p)`. -/
theorem evalNeighbourhood_subst {P : Type u} {Q : Type v} {X : Type w} [Preorder X]
    (S : NeighbourhoodSpace X) (v : Q → Upset X) (σ : P → Formula Q) (A : Formula P) :
    evalNeighbourhood S v (A.subst σ) =
      evalNeighbourhood S (fun p => evalNeighbourhood S v (σ p)) A := by
  induction A <;> simp_all

/-- Worldwise forcing `(S, v), x ⊩ A` on a neighbourhood space `S`, defined by membership
`x ∈ (evalNeighbourhood S v A).toSet`. -/
def ForcesNeighbourhood {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (x : X) (A : Formula P) : Prop :=
  x ∈ (evalNeighbourhood S v A).toSet

/-- Unfolding equation for `ForcesNeighbourhood`. -/
theorem forcesNeighbourhood_def {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesNeighbourhood S v x A = (x ∈ (evalNeighbourhood S v A).toSet) := rfl

/-- Equivalence characterization of `ForcesNeighbourhood`. -/
@[simp, grind =]
theorem forcesNeighbourhood_iff {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesNeighbourhood S v x A ↔ x ∈ (evalNeighbourhood S v A).toSet := Iff.rfl

/-- Upward persistence of worldwise forcing along `x ≤ y` on a neighbourhood space. -/
theorem ForcesNeighbourhood.mono {P : Type u} {X : Type w} [Preorder X] {S : NeighbourhoodSpace X}
    {v : P → Upset X} {x y : X} {A : Formula P} (hxy : x ≤ y)
    (hx : ForcesNeighbourhood S v x A) : ForcesNeighbourhood S v y A :=
  (evalNeighbourhood S v A).mem_toSet_of_le hxy hx

/-- Worldwise forcing `(S, v), x ⊩ Γ` of a set of formulas `Γ` on a neighbourhood space `S`. -/
def ForcesSetNeighbourhood {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (v : P → Upset X) (x : X) (Γ : Set (Formula P)) : Prop :=
  ∀ B ∈ Γ, ForcesNeighbourhood S v x B

/-- Unfolding equation for `ForcesSetNeighbourhood`. -/
theorem forcesSetNeighbourhood_def {P : Type u} {X : Type w} [Preorder X]
    (S : NeighbourhoodSpace X) (v : P → Upset X) (x : X) (Γ : Set (Formula P)) :
    ForcesSetNeighbourhood S v x Γ = (∀ B ∈ Γ, ForcesNeighbourhood S v x B) := rfl

/-- Equivalence characterization of `ForcesSetNeighbourhood`. -/
theorem forcesSetNeighbourhood_iff {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} {v : P → Upset X} {x : X} {Γ : Set (Formula P)} :
    ForcesSetNeighbourhood S v x Γ ↔ ∀ B ∈ Γ, ForcesNeighbourhood S v x B := Iff.rfl

/-- The empty set of formulas is forced at every world of a neighbourhood space. -/
@[simp]
theorem forcesSetNeighbourhood_empty {P : Type u} {X : Type w} [Preorder X]
    (S : NeighbourhoodSpace X) (v : P → Upset X) (x : X) :
    ForcesSetNeighbourhood S v x (∅ : Set (Formula P)) :=
  fun _ h => False.elim h

/-- Space validity of a formula `A` on a neighbourhood space `S`, requiring
`evalNeighbourhood S v A = ⊤` for every valuation `v : P → Upset X`. -/
def ValidOnNeighbourhoodSpace {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (A : Formula P) : Prop :=
  ∀ v : P → Upset X, evalNeighbourhood S v A = ⊤

/-- Unfolding equation for `ValidOnNeighbourhoodSpace`. -/
theorem validOnNeighbourhoodSpace_def {P : Type u} {X : Type w} [Preorder X]
    (S : NeighbourhoodSpace X) (A : Formula P) :
    ValidOnNeighbourhoodSpace S A = (∀ v : P → Upset X, evalNeighbourhood S v A = ⊤) := rfl

/-- Equivalence characterization of `ValidOnNeighbourhoodSpace`. -/
theorem validOnNeighbourhoodSpace_iff {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} {A : Formula P} :
    ValidOnNeighbourhoodSpace S A ↔ ∀ v : P → Upset X, evalNeighbourhood S v A = ⊤ := Iff.rfl

/-- A formula is valid on `S` if and only if it is forced at every world `x : X` under every
valuation `v : P → Upset X`. -/
theorem validOnNeighbourhoodSpace_iff_forall_forcesNeighbourhood {P : Type u} {X : Type w}
    [Preorder X] {S : NeighbourhoodSpace X} {A : Formula P} :
    ValidOnNeighbourhoodSpace S A ↔
      ∀ (v : P → Upset X) (x : X), ForcesNeighbourhood S v x A := by
  constructor
  · intro h v x
    rw [forcesNeighbourhood_iff, h v, Upset.toSet_top]
    trivial
  · intro h v
    ext x
    simp only [Upset.toSet_top, Set.mem_univ, iff_true]
    exact (forcesNeighbourhood_iff S v x A).mp (h v x)

/-- Single-space semantic consequence `Γ ⊩_S A` on a fixed neighbourhood space `S`: for every
valuation `v : P → Upset X` and world `x : X`, forcing `Γ` at `x` implies forcing `A` at `x`. -/
def NeighbourhoodSpaceEntails {P : Type u} {X : Type w} [Preorder X] (S : NeighbourhoodSpace X)
    (Γ : Set (Formula P)) (A : Formula P) : Prop :=
  ∀ (v : P → Upset X) (x : X), ForcesSetNeighbourhood S v x Γ → ForcesNeighbourhood S v x A

/-- Unfolding equation for `NeighbourhoodSpaceEntails`. -/
theorem neighbourhoodSpaceEntails_def {P : Type u} {X : Type w} [Preorder X]
    (S : NeighbourhoodSpace X) (Γ : Set (Formula P)) (A : Formula P) :
    NeighbourhoodSpaceEntails S Γ A =
      (∀ (v : P → Upset X) (x : X),
        ForcesSetNeighbourhood S v x Γ → ForcesNeighbourhood S v x A) := rfl

/-- Equivalence characterization of `NeighbourhoodSpaceEntails`. -/
theorem neighbourhoodSpaceEntails_iff {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} {Γ : Set (Formula P)} {A : Formula P} :
    NeighbourhoodSpaceEntails S Γ A ↔
      ∀ (v : P → Upset X) (x : X),
        ForcesSetNeighbourhood S v x Γ → ForcesNeighbourhood S v x A := Iff.rfl

/-- Single-space semantic consequence from `∅` coincides with validity on `S`. -/
theorem neighbourhoodSpaceEntails_empty_iff_validOnNeighbourhoodSpace {P : Type u} {X : Type w}
    [Preorder X] {S : NeighbourhoodSpace X} {A : Formula P} :
    NeighbourhoodSpaceEntails S ∅ A ↔ ValidOnNeighbourhoodSpace S A := by
  rw [validOnNeighbourhoodSpace_iff_forall_forcesNeighbourhood, neighbourhoodSpaceEntails_iff]
  exact ⟨fun h v x => h v x (forcesSetNeighbourhood_empty S v x), fun h v x _ => h v x⟩

/-! ### Filtered Neighbourhood Spaces and Modal Axiom Correspondence -/

namespace NeighbourhoodSpace

section Filtered

variable {X : Type w} [Preorder X]

/-- A neighbourhood space `S` is filtered when for every world `x : X` and upsets `U, V : Upset X`,
both `U` and `V` belong to `S.nbhd x` if and only if their binary meet `U ⊓ V` belongs to
`S.nbhd x`. -/
def IsFiltered (S : NeighbourhoodSpace X) : Prop :=
  ∀ (x : X) (U V : Upset X), U ∈ S.nbhd x ∧ V ∈ S.nbhd x ↔ U ⊓ V ∈ S.nbhd x

/-- Unfolding equation for `NeighbourhoodSpace.IsFiltered`. -/
theorem isFiltered_def (S : NeighbourhoodSpace X) :
    S.IsFiltered =
      (∀ (x : X) (U V : Upset X), U ∈ S.nbhd x ∧ V ∈ S.nbhd x ↔ U ⊓ V ∈ S.nbhd x) := rfl

/-- Equivalence characterization of `NeighbourhoodSpace.IsFiltered`. -/
theorem isFiltered_iff {S : NeighbourhoodSpace X} :
    S.IsFiltered ↔
      ∀ (x : X) (U V : Upset X), U ∈ S.nbhd x ∧ V ∈ S.nbhd x ↔ U ⊓ V ∈ S.nbhd x := Iff.rfl

/-- A neighbourhood space `S` is filtered if and only if its upset operator `S.interiorOp`
preserves binary meets (`(I_3)`): `i_N(U ⊓ V) = i_N(U) ⊓ i_N(V)`. -/
theorem isFiltered_iff_interiorOp_inf {S : NeighbourhoodSpace X} :
    S.IsFiltered ↔ ∀ U V : Upset X, S.interiorOp (U ⊓ V) = S.interiorOp U ⊓ S.interiorOp V := by
  constructor
  · intro h U V
    ext x
    simp only [mem_toSet_interiorOp_iff, Upset.toSet_inf, Set.mem_inter_iff]
    exact (h x U V).symm
  · intro h x U V
    simp only [← mem_toSet_interiorOp_iff, ← Set.mem_inter_iff, ← Upset.toSet_inf, h U V]

/-- Binary meet preservation `S.interiorOp (U ⊓ V) = S.interiorOp U ⊓ S.interiorOp V` for a
filtered neighbourhood space. -/
theorem IsFiltered.interiorOp_inf {S : NeighbourhoodSpace X} (hF : S.IsFiltered)
    (U V : Upset X) : S.interiorOp (U ⊓ V) = S.interiorOp U ⊓ S.interiorOp V :=
  isFiltered_iff_interiorOp_inf.mp hF U V

/-- For any filtered neighbourhood space `S`, the upset operator `S.interiorOp` is monotone. -/
theorem IsFiltered.monotone_interiorOp {S : NeighbourhoodSpace X} (hF : S.IsFiltered) :
    Monotone S.interiorOp :=
  monotone_of_map_inf hF.interiorOp_inf

/-- Sub-multiplicativity of `S.interiorOp` over Heyting implication `⇨` on a filtered
neighbourhood space. -/
theorem IsFiltered.interiorOp_himp_le {S : NeighbourhoodSpace X} (hF : S.IsFiltered)
    (a b : Upset X) : S.interiorOp (a ⇨ b) ≤ S.interiorOp a ⇨ S.interiorOp b := by
  rw [le_himp_iff, ← hF.interiorOp_inf]
  exact hF.monotone_interiorOp himp_inf_le

/-- Every formula-level instance `□(A → B) → (□A → □B)` of modal distribution is valid on a
filtered neighbourhood space. -/
theorem IsFiltered.validOnNeighbourhoodSpace_box_imp {P : Type u} {S : NeighbourhoodSpace X}
    (hF : S.IsFiltered) (A B : Formula P) :
    ValidOnNeighbourhoodSpace S (.imp (.box (.imp A B)) (.imp (.box A) (.box B))) := by
  intro v
  simp [hF.interiorOp_himp_le]

/-- Modal distribution axiom `(K)` (`□(p → q) → (□p → □q)`) is valid on every filtered
neighbourhood space. -/
theorem IsFiltered.validOnNeighbourhoodSpace_axiomK {P : Type u} {S : NeighbourhoodSpace X}
    (hF : S.IsFiltered) (p q : P) :
    ValidOnNeighbourhoodSpace S (axiomK p q) :=
  hF.validOnNeighbourhoodSpace_box_imp (.var p) (.var q)

end Filtered

end NeighbourhoodSpace

/-- Modal reflexivity axiom `(T)` (`□p → p`) is valid on a neighbourhood space `S` if and only if
`S.interiorOp` satisfies deflation `(I_1)`: `∀ a : Upset X, S.interiorOp a ≤ a`. -/
theorem validOnNeighbourhoodSpace_axiomT_iff {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} (p : P) :
    ValidOnNeighbourhoodSpace S (axiomT p) ↔ ∀ a : Upset X, S.interiorOp a ≤ a := by
  constructor
  · intro h a
    have hv : evalNeighbourhood S (fun _ => a) (.imp (.box (.var p)) (.var p)) = ⊤ := h _
    simpa using hv
  · intro hI1 v
    change evalNeighbourhood S v (.imp (.box (.var p)) (.var p)) = ⊤
    simp [hI1 (v p)]

/-- Modal transitivity axiom `(4)` (`□p → □□p`) is valid on a neighbourhood space `S` if and only
if `S.interiorOp` satisfies co-idempotence `(I_2)`:
`∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a)`. -/
theorem validOnNeighbourhoodSpace_axiomFour_iff {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} (p : P) :
    ValidOnNeighbourhoodSpace S (axiomFour p) ↔
      ∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a) := by
  constructor
  · intro h a
    have hv : evalNeighbourhood S (fun _ => a) (.imp (.box (.var p)) (.box (.box (.var p)))) = ⊤ :=
      h _
    simpa using hv
  · intro hI2 v
    change evalNeighbourhood S v (.imp (.box (.var p)) (.box (.box (.var p)))) = ⊤
    simp [hI2 (v p)]

/-- Necessitated ex-falso formula `□(⊥ → p)` is valid on a neighbourhood space `S` if and only if
`S.interiorOp` satisfies unit preservation `(I_4)`: `S.interiorOp ⊤ = ⊤`. -/
theorem validOnNeighbourhoodSpace_box_bot_imp_iff {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} (p : P) :
    ValidOnNeighbourhoodSpace S (.box (.imp .bot (.var p))) ↔ S.interiorOp ⊤ = ⊤ := by
  constructor
  · intro h
    simpa using h (fun _ => ⊥)
  · intro hTop v
    simp [hTop]

/-- Necessitated ex-falso formula `□(⊥ → p)` is valid on `S` if and only if the unit upset `⊤`
belongs to `S.nbhd x` at every world `x : X`. -/
theorem validOnNeighbourhoodSpace_box_bot_imp_iff_forall_top_mem_nbhd {P : Type u} {X : Type w}
    [Preorder X] {S : NeighbourhoodSpace X} (p : P) :
    ValidOnNeighbourhoodSpace S (.box (.imp .bot (.var p))) ↔
      ∀ x : X, (⊤ : Upset X) ∈ S.nbhd x :=
  (validOnNeighbourhoodSpace_box_bot_imp_iff p).trans
    NeighbourhoodSpace.interiorOp_top_eq_top_iff_forall_top_mem_nbhd

namespace NeighbourhoodSpace

/-- Bundled modal correspondence on a filtered neighbourhood space: `(K)` is valid, `(T)` is valid
iff `S.interiorOp` satisfies `(I_1)`, and `(4)` is valid iff `S.interiorOp` satisfies `(I_2)`. -/
theorem IsFiltered.modal_axiom_correspondence {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} (hF : S.IsFiltered) (p q : P) :
    ValidOnNeighbourhoodSpace S (axiomK p q) ∧
      (ValidOnNeighbourhoodSpace S (axiomT p) ↔ ∀ a : Upset X, S.interiorOp a ≤ a) ∧
      (ValidOnNeighbourhoodSpace S (axiomFour p) ↔
        ∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a)) :=
  ⟨hF.validOnNeighbourhoodSpace_axiomK p q,
    validOnNeighbourhoodSpace_axiomT_iff p,
    validOnNeighbourhoodSpace_axiomFour_iff p⟩

end NeighbourhoodSpace

/-! ### Counterexamples to the Transposed `(4)` / `(T)` Labels on Filtered Spaces -/

/-- The all-upsets neighbourhood space on `X`, assigning `Set.univ` at every point so that every
upset has interior `⊤`. -/
def allNeighbourhoodSpace (X : Type u) [Preorder X] : NeighbourhoodSpace X where
  nbhd _ := Set.univ
  mono := by intro _ _ _ _ _; trivial

/-- Every upset belongs to `(allNeighbourhoodSpace X).nbhd x` at every world `x : X`. -/
@[simp, grind =]
theorem nbhd_allNeighbourhoodSpace (X : Type u) [Preorder X] (x : X) :
    (allNeighbourhoodSpace X).nbhd x = Set.univ := rfl

/-- On `allNeighbourhoodSpace X`, the induced upset operator sends every upset to `⊤`. -/
@[simp, grind =]
theorem interiorOp_allNeighbourhoodSpace {X : Type u} [Preorder X] (a : Upset X) :
    (allNeighbourhoodSpace X).interiorOp a = ⊤ := by
  ext x; simp

/-- `allNeighbourhoodSpace X` is a filtered neighbourhood space. -/
theorem isFiltered_allNeighbourhoodSpace (X : Type u) [Preorder X] :
    (allNeighbourhoodSpace X).IsFiltered := by
  intro x U V; simp

/-- `allNeighbourhoodSpace X` satisfies co-idempotence `(I_2)`. -/
theorem le_idem_allNeighbourhoodSpace (X : Type u) [Preorder X] (a : Upset X) :
    (allNeighbourhoodSpace X).interiorOp a ≤
      (allNeighbourhoodSpace X).interiorOp ((allNeighbourhoodSpace X).interiorOp a) := by
  simp

/-- On any nonempty preordered set `X`, `allNeighbourhoodSpace X` fails deflation `(I_1)` at `⊥`,
since `i_N(⊥) = ⊤ ≠ ⊥`. -/
theorem not_le_self_allNeighbourhoodSpace_of_nonempty (X : Type u) [Preorder X] [Nonempty X] :
    ¬ ∀ a : Upset X, (allNeighbourhoodSpace X).interiorOp a ≤ a := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hBot : (⊤ : Upset X) ≤ ⊥ := by simpa using h ⊥
  have hx₀ : x₀ ∈ (⊥ : Upset X).toSet := Upset.le_iff_subset.mp hBot (by simp)
  simp at hx₀

/-- Concrete filtered neighbourhood space on `Fin 2` satisfying `(I_2)` and validating `axiomFour`,
yet failing `(I_1)` and refuting `axiomT`, witnessing that `(4)` does not correspond to `(I_1)` and
`(I_2)` does not imply `(T)`. -/
theorem exists_filtered_valid_axiomFour_not_le_self_and_not_valid_axiomT :
    ∃ S : NeighbourhoodSpace (Fin 2),
      S.IsFiltered ∧
      (∀ a : Upset (Fin 2), S.interiorOp a ≤ S.interiorOp (S.interiorOp a)) ∧
      ValidOnNeighbourhoodSpace S (axiomFour (0 : ℕ)) ∧
      ¬ (∀ a : Upset (Fin 2), S.interiorOp a ≤ a) ∧
      ¬ ValidOnNeighbourhoodSpace S (axiomT (0 : ℕ)) := by
  refine ⟨allNeighbourhoodSpace (Fin 2), isFiltered_allNeighbourhoodSpace (Fin 2),
    le_idem_allNeighbourhoodSpace (Fin 2), ?_,
    not_le_self_allNeighbourhoodSpace_of_nonempty (Fin 2), ?_⟩
  · exact (validOnNeighbourhoodSpace_axiomFour_iff (0 : ℕ)).mpr
      (le_idem_allNeighbourhoodSpace (Fin 2))
  · rw [validOnNeighbourhoodSpace_axiomT_iff]
    exact not_le_self_allNeighbourhoodSpace_of_nonempty (Fin 2)

/-- Filtered neighbourhood space on the two-element chain `Fin 2` (`0 ≤ 1`) with `nbhd 0 = ∅` and
`nbhd 1 = {⊤}`, so `i_N(⊤) = {1}` while `i_N(a) = ⊥` for every proper upset `a ≠ ⊤`. -/
def fin2TopAtOneNeighbourhoodSpace : NeighbourhoodSpace (Fin 2) where
  nbhd x := if x = 0 then ∅ else {⊤}
  mono := by
    intro x y hxy a ha
    rcases eq_or_ne x 0 with rfl | hx
    · simp at ha
    · have hy : y ≠ 0 := fun hy0 => hx (Fin.le_zero_iff.mp (hy0 ▸ hxy))
      simpa [hx, hy] using ha

/-- `fin2TopAtOneNeighbourhoodSpace` is filtered because `∅` and `{⊤}` are both closed under binary
upset meets in `Upset (Fin 2)`. -/
theorem isFiltered_fin2TopAtOneNeighbourhoodSpace :
    fin2TopAtOneNeighbourhoodSpace.IsFiltered := by
  intro x U V
  change (U ∈ (if x = 0 then (∅ : Set (Upset (Fin 2))) else {⊤}) ∧
      V ∈ (if x = 0 then (∅ : Set (Upset (Fin 2))) else {⊤})) ↔
    U ⊓ V ∈ (if x = 0 then (∅ : Set (Upset (Fin 2))) else {⊤})
  split_ifs <;> simp

/-- `fin2TopAtOneNeighbourhoodSpace` satisfies deflation `(I_1)`: `i_N(a) ≤ a` for every upset `a`
on `Fin 2`. -/
theorem le_self_fin2TopAtOneNeighbourhoodSpace (a : Upset (Fin 2)) :
    fin2TopAtOneNeighbourhoodSpace.interiorOp a ≤ a := by
  rw [Upset.le_iff_subset]
  intro x hx
  rw [NeighbourhoodSpace.mem_toSet_interiorOp_iff] at hx
  change a ∈ (if x = 0 then (∅ : Set (Upset (Fin 2))) else {⊤}) at hx
  split_ifs at hx with hx0
  · exact False.elim hx
  · rw [Set.mem_singleton_iff.mp hx, Upset.toSet_top]
    trivial

/-- `fin2TopAtOneNeighbourhoodSpace` fails co-idempotence `(I_2)` at `⊤`, because `1 ∈ i_N(⊤)`
whereas `0 ∉ i_N(⊤)` implies `i_N(⊤) ≠ ⊤` and hence `1 ∉ i_N(i_N(⊤)) = ⊥`. -/
theorem not_le_idem_fin2TopAtOneNeighbourhoodSpace :
    ¬ ∀ a : Upset (Fin 2),
      fin2TopAtOneNeighbourhoodSpace.interiorOp a ≤
        fin2TopAtOneNeighbourhoodSpace.interiorOp
          (fin2TopAtOneNeighbourhoodSpace.interiorOp a) := by
  intro h
  have hTop : fin2TopAtOneNeighbourhoodSpace.interiorOp ⊤ ≠ ⊤ := by
    intro hEq
    have h0 : (0 : Fin 2) ∈ (fin2TopAtOneNeighbourhoodSpace.interiorOp ⊤).toSet := by
      rw [hEq, Upset.toSet_top]; trivial
    rw [NeighbourhoodSpace.mem_toSet_interiorOp_iff] at h0
    change (⊤ : Upset (Fin 2)) ∈ (if (0 : Fin 2) = 0 then ∅ else {⊤}) at h0
    simp at h0
  have h1In : (1 : Fin 2) ∈ (fin2TopAtOneNeighbourhoodSpace.interiorOp ⊤).toSet := by
    rw [NeighbourhoodSpace.mem_toSet_interiorOp_iff]
    change (⊤ : Upset (Fin 2)) ∈ (if (1 : Fin 2) = 0 then ∅ else {⊤})
    simp
  have h1Idem := Upset.le_iff_subset.mp (h ⊤) h1In
  rw [NeighbourhoodSpace.mem_toSet_interiorOp_iff] at h1Idem
  change fin2TopAtOneNeighbourhoodSpace.interiorOp ⊤ ∈
    (if (1 : Fin 2) = 0 then (∅ : Set (Upset (Fin 2))) else {⊤}) at h1Idem
  simp [hTop] at h1Idem

/-- Concrete filtered neighbourhood space on `Fin 2` satisfying `(I_1)` and validating `axiomT`,
yet failing `(I_2)` and refuting `axiomFour`, witnessing that `(T)` does not correspond to `(I_2)`
and `(I_1)` does not imply `(4)`. -/
theorem exists_filtered_valid_axiomT_not_le_idem_and_not_valid_axiomFour :
    ∃ S : NeighbourhoodSpace (Fin 2),
      S.IsFiltered ∧
      (∀ a : Upset (Fin 2), S.interiorOp a ≤ a) ∧
      ValidOnNeighbourhoodSpace S (axiomT (0 : ℕ)) ∧
      ¬ (∀ a : Upset (Fin 2), S.interiorOp a ≤ S.interiorOp (S.interiorOp a)) ∧
      ¬ ValidOnNeighbourhoodSpace S (axiomFour (0 : ℕ)) := by
  refine ⟨fin2TopAtOneNeighbourhoodSpace, isFiltered_fin2TopAtOneNeighbourhoodSpace,
    le_self_fin2TopAtOneNeighbourhoodSpace, ?_, not_le_idem_fin2TopAtOneNeighbourhoodSpace, ?_⟩
  · exact (validOnNeighbourhoodSpace_axiomT_iff (0 : ℕ)).mpr
      le_self_fin2TopAtOneNeighbourhoodSpace
  · rw [validOnNeighbourhoodSpace_axiomFour_iff]
    exact not_le_idem_fin2TopAtOneNeighbourhoodSpace

/-! ### Propositional Axiom Validity on Arbitrary Neighbourhood Spaces -/

namespace Formula

/-- Predicate characterizing formulas with no occurrences of the necessity connective `□`. -/
def IsBoxFree {P : Type u} : Formula P → Prop
  | .var _ => True
  | .bot => True
  | .or A B => A.IsBoxFree ∧ B.IsBoxFree
  | .and A B => A.IsBoxFree ∧ B.IsBoxFree
  | .imp A B => A.IsBoxFree ∧ B.IsBoxFree
  | .box _ => False

/-- Structural characterization of `Formula.IsBoxFree`. -/
theorem isBoxFree_def {P : Type u} (A : Formula P) :
    A.IsBoxFree =
      match A with
      | .var _ => True
      | .bot => True
      | .or B C => B.IsBoxFree ∧ C.IsBoxFree
      | .and B C => B.IsBoxFree ∧ C.IsBoxFree
      | .imp B C => B.IsBoxFree ∧ C.IsBoxFree
      | .box _ => False := by
  cases A <;> rfl

/-- Propositional variables are box-free. -/
@[simp]
theorem isBoxFree_var {P : Type u} (p : P) : (Formula.var p).IsBoxFree := trivial

/-- Falsity `⊥` is box-free. -/
@[simp]
theorem isBoxFree_bot {P : Type u} : (Formula.bot : Formula P).IsBoxFree := trivial

/-- Disjunction `A ∨ B` is box-free iff both `A` and `B` are box-free. -/
@[simp, grind =]
theorem isBoxFree_or {P : Type u} (A B : Formula P) :
    (A.or B).IsBoxFree ↔ A.IsBoxFree ∧ B.IsBoxFree := Iff.rfl

/-- Conjunction `A ∧ B` is box-free iff both `A` and `B` are box-free. -/
@[simp, grind =]
theorem isBoxFree_and {P : Type u} (A B : Formula P) :
    (A.and B).IsBoxFree ↔ A.IsBoxFree ∧ B.IsBoxFree := Iff.rfl

/-- Implication `A → B` is box-free iff both `A` and `B` are box-free. -/
@[simp, grind =]
theorem isBoxFree_imp {P : Type u} (A B : Formula P) :
    (A.imp B).IsBoxFree ↔ A.IsBoxFree ∧ B.IsBoxFree := Iff.rfl

/-- Boxed formulas `□A` are never box-free. -/
@[simp]
theorem not_isBoxFree_box {P : Type u} (A : Formula P) : ¬ A.box.IsBoxFree := id

end Formula

/-- On any box-free formula `A`, evaluation on an arbitrary neighbourhood space `S` coincides with
evaluation on any interior preorder frame `F` over the same preordered set `X`. -/
theorem evalNeighbourhood_eq_evalInterior_of_isBoxFree {P : Type u} {X : Type w} [Preorder X]
    (S : NeighbourhoodSpace X) (F : InteriorPreorderFrame X) (v : P → Upset X)
    {A : Formula P} (hA : A.IsBoxFree) :
    evalNeighbourhood S v A = evalInterior F v A := by
  induction A with
  | var _ => rfl
  | bot => rfl
  | or _ _ ihB ihC => simp [ihB hA.1, ihC hA.2]
  | and _ _ ihB ihC => simp [ihB hA.1, ihC hA.2]
  | imp _ _ ihB ihC => simp [ihB hA.1, ihC hA.2]
  | box _ => exact False.elim hA

/-- Every propositional `iS4h` axiom `A_1`–`A_9` is box-free. -/
theorem IsPropositionalAxiom.isBoxFree {P : Type u} {A : Formula P}
    (hAx : IsPropositionalAxiom A) : A.IsBoxFree := by
  rcases hAx with ⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q, r⟩ |
      ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p⟩
  · change (Formula.imp (.var p) (.imp (.var q) (.var p))).IsBoxFree; simp
  · change (Formula.imp (.imp (.var p) (.imp (.var q) (.var r)))
      (.imp (.imp (.var p) (.var q)) (.imp (.var p) (.var r)))).IsBoxFree; simp
  · change (Formula.imp (.var p) (.or (.var p) (.var q))).IsBoxFree; simp
  · change (Formula.imp (.var q) (.or (.var p) (.var q))).IsBoxFree; simp
  · change (Formula.imp (.imp (.var p) (.var r))
      (.imp (.imp (.var q) (.var r)) (.imp (.or (.var p) (.var q)) (.var r)))).IsBoxFree; simp
  · change (Formula.imp (.and (.var p) (.var q)) (.var p)).IsBoxFree; simp
  · change (Formula.imp (.and (.var p) (.var q)) (.var q)).IsBoxFree; simp
  · change (Formula.imp (.imp (.var p) (.var q))
      (.imp (.imp (.var p) (.var r)) (.imp (.var p) (.and (.var q) (.var r))))).IsBoxFree; simp
  · change (Formula.imp .bot (.var p)).IsBoxFree; simp

/-- Every intuitionistic propositional axiom (`A_1`–`A_9`) of `iS4h` is valid on every
neighbourhood space `S`, with no filteredness or coherence requirement. -/
theorem IsPropositionalAxiom.validOnNeighbourhoodSpace {P : Type u} {X : Type w} [Preorder X]
    {S : NeighbourhoodSpace X} {A : Formula P} (hAx : IsPropositionalAxiom A) :
    ValidOnNeighbourhoodSpace S A := by
  intro v
  rw [evalNeighbourhood_eq_evalInterior_of_isBoxFree S (InteriorPreorderFrame.id X) v
    hAx.isBoxFree]
  exact validOnInteriorFrame_iff.mp (hAx.validOnInteriorFrame (InteriorPreorderFrame.id X)) v

/-! ### Literal Coherence, Unit-Preserving Coherence, and Missing-`(I_4)` Counterexamples -/

namespace NeighbourhoodSpace

section Coherence

variable {X : Type w} [Preorder X]

/-- Literal three-condition coherence predicate on a neighbourhood space `S`, requiring `S` to be
filtered (`(I_3)`) and `S.interiorOp` to satisfy `(I_1)` and `(I_2)`, without requiring unit
preservation `(I_4)`. -/
def IsLiteralCoherent (S : NeighbourhoodSpace X) : Prop :=
  S.IsFiltered ∧
    (∀ a : Upset X, S.interiorOp a ≤ a) ∧
    (∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a))

/-- Unfolding equation for `NeighbourhoodSpace.IsLiteralCoherent`. -/
theorem isLiteralCoherent_def (S : NeighbourhoodSpace X) :
    S.IsLiteralCoherent =
      (S.IsFiltered ∧
        (∀ a : Upset X, S.interiorOp a ≤ a) ∧
        (∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a))) := rfl

/-- Equivalence characterization of `NeighbourhoodSpace.IsLiteralCoherent`. -/
theorem isLiteralCoherent_iff {S : NeighbourhoodSpace X} :
    S.IsLiteralCoherent ↔
      S.IsFiltered ∧
        (∀ a : Upset X, S.interiorOp a ≤ a) ∧
        (∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a)) := Iff.rfl

/-- For a filtered neighbourhood space `S`, `S.IsLiteralCoherent` holds if and only if both modal
axioms `(4)` and `(T)` are valid on `S`. -/
theorem IsFiltered.isLiteralCoherent_iff_valid_axiomFour_and_axiomT {P : Type u}
    {S : NeighbourhoodSpace X} (hF : S.IsFiltered) (p : P) :
    S.IsLiteralCoherent ↔
      ValidOnNeighbourhoodSpace S (axiomFour p) ∧ ValidOnNeighbourhoodSpace S (axiomT p) := by
  rw [isLiteralCoherent_iff, Papers.arxiv_2608_18947.validOnNeighbourhoodSpace_axiomFour_iff,
    Papers.arxiv_2608_18947.validOnNeighbourhoodSpace_axiomT_iff]
  exact ⟨fun ⟨_, hI1, hI2⟩ => ⟨hI2, hI1⟩, fun ⟨hI2, hI1⟩ => ⟨hF, hI1, hI2⟩⟩

/-- Unit-preserving coherence predicate on a neighbourhood space `S`, requiring filteredness
(`(I_3)`), deflation `(I_1)`, co-idempotence `(I_2)`, and unit preservation `(I_4): i_N(⊤) = ⊤`. -/
def IsCoherent (S : NeighbourhoodSpace X) : Prop :=
  S.IsFiltered ∧
    (∀ a : Upset X, S.interiorOp a ≤ a) ∧
    (∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a)) ∧
    S.interiorOp ⊤ = ⊤

/-- Unfolding equation for `NeighbourhoodSpace.IsCoherent`. -/
theorem isCoherent_def (S : NeighbourhoodSpace X) :
    S.IsCoherent =
      (S.IsFiltered ∧
        (∀ a : Upset X, S.interiorOp a ≤ a) ∧
        (∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a)) ∧
        S.interiorOp ⊤ = ⊤) := rfl

/-- Equivalence characterization of `NeighbourhoodSpace.IsCoherent`. -/
theorem isCoherent_iff {S : NeighbourhoodSpace X} :
    S.IsCoherent ↔
      S.IsFiltered ∧
        (∀ a : Upset X, S.interiorOp a ≤ a) ∧
        (∀ a : Upset X, S.interiorOp a ≤ S.interiorOp (S.interiorOp a)) ∧
        S.interiorOp ⊤ = ⊤ := Iff.rfl

/-- `S.IsCoherent` decomposes as `S.IsLiteralCoherent` together with unit preservation
`S.interiorOp ⊤ = ⊤`. -/
theorem isCoherent_iff_isLiteralCoherent_and_interiorOp_top {S : NeighbourhoodSpace X} :
    S.IsCoherent ↔ S.IsLiteralCoherent ∧ S.interiorOp ⊤ = ⊤ := by
  rw [isCoherent_iff, isLiteralCoherent_iff]; tauto

/-- A neighbourhood space `S` is coherent if and only if its induced upset operator `S.interiorOp`
is an interior operator (`(I_1)`–`(I_4)`) on the Heyting algebra `Upset X`. -/
theorem isCoherent_iff_isInteriorOperator {S : NeighbourhoodSpace X} :
    S.IsCoherent ↔ IsInteriorOperator S.interiorOp := by
  rw [isCoherent_iff, isInteriorOperator_iff, isFiltered_iff_interiorOp_inf]; tauto

/-- Filteredness projection from `S.IsCoherent`. -/
theorem IsCoherent.isFiltered {S : NeighbourhoodSpace X} (hC : S.IsCoherent) : S.IsFiltered :=
  hC.1

/-- Deflation `(I_1)` projection from `S.IsCoherent`. -/
theorem IsCoherent.le_self {S : NeighbourhoodSpace X} (hC : S.IsCoherent) (a : Upset X) :
    S.interiorOp a ≤ a := hC.2.1 a

/-- Co-idempotence `(I_2)` projection from `S.IsCoherent`. -/
theorem IsCoherent.le_idem {S : NeighbourhoodSpace X} (hC : S.IsCoherent) (a : Upset X) :
    S.interiorOp a ≤ S.interiorOp (S.interiorOp a) := hC.2.2.1 a

/-- Unit preservation `(I_4)` projection from `S.IsCoherent`. -/
theorem IsCoherent.interiorOp_top {S : NeighbourhoodSpace X} (hC : S.IsCoherent) :
    S.interiorOp ⊤ = ⊤ := hC.2.2.2

/-- Every coherent neighbourhood space satisfies literal three-condition coherence. -/
theorem IsCoherent.isLiteralCoherent {S : NeighbourhoodSpace X} (hC : S.IsCoherent) :
    S.IsLiteralCoherent := ⟨hC.1, hC.2.1, hC.2.2.1⟩

/-- For a filtered neighbourhood space `S`, full unit-preserving coherence holds if and only if
`(4)`, `(T)`, and `□(⊥ → p)` are all valid on `S`. -/
theorem IsFiltered.isCoherent_iff_valid_axiomFour_and_axiomT_and_box_bot_imp {P : Type u}
    {S : NeighbourhoodSpace X} (hF : S.IsFiltered) (p : P) :
    S.IsCoherent ↔
      ValidOnNeighbourhoodSpace S (axiomFour p) ∧
        ValidOnNeighbourhoodSpace S (axiomT p) ∧
        ValidOnNeighbourhoodSpace S (.box (.imp .bot (.var p))) := by
  rw [isCoherent_iff_isLiteralCoherent_and_interiorOp_top,
    hF.isLiteralCoherent_iff_valid_axiomFour_and_axiomT p,
    validOnNeighbourhoodSpace_box_bot_imp_iff p, and_assoc]

end Coherence

end NeighbourhoodSpace

/-- Bundled coherent neighbourhood space `(X, ≤, N)`, equipping a preordered set `X` with a
monotone neighbourhood space satisfying filteredness and `(I_1)`, `(I_2)`, and `(I_4)`. -/
@[ext]
structure CoherentNeighbourhoodSpace (X : Type u) [Preorder X] : Type u where
  /-- Underlying monotone neighbourhood space `(X, ≤, N)`. -/
  toNeighbourhoodSpace : NeighbourhoodSpace X
  /-- Proof that `toNeighbourhoodSpace` satisfies full unit-preserving coherence. -/
  isCoherent : toNeighbourhoodSpace.IsCoherent

namespace CoherentNeighbourhoodSpace

variable {X : Type u} [Preorder X]

/-- Forgetful projection `toNeighbourhoodSpace` is injective. -/
theorem toNeighbourhoodSpace_injective :
    Function.Injective (toNeighbourhoodSpace (X := X)) := by
  intro S₁ S₂ h; ext x a; rw [h]

/-- The upset operator of any coherent neighbourhood space is an interior operator on `Upset X`. -/
theorem isInteriorOperator (S : CoherentNeighbourhoodSpace X) :
    IsInteriorOperator S.toNeighbourhoodSpace.interiorOp :=
  NeighbourhoodSpace.isCoherent_iff_isInteriorOperator.mp S.isCoherent

variable (X) in
/-- Principal coherent neighbourhood space on `X`, with `nbhd x = {a : Upset X | x ∈ a.toSet}`
inducing the identity interior operator on `Upset X`. -/
def id : CoherentNeighbourhoodSpace X where
  toNeighbourhoodSpace :=
    { nbhd := fun x => {a : Upset X | x ∈ a.toSet}
      mono := by intro x y hxy a hx; exact a.mem_toSet_of_le hxy hx }
  isCoherent := by
    refine ⟨fun _ _ _ => Iff.rfl, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
    ext x; simp

/-- `CoherentNeighbourhoodSpace X` is inhabited by `CoherentNeighbourhoodSpace.id X`. -/
instance : Inhabited (CoherentNeighbourhoodSpace X) :=
  ⟨id X⟩

end CoherentNeighbourhoodSpace

/-- Empty neighbourhood space on `X`, assigning `nbhd x = ∅` at every world `x : X`. -/
def emptyNeighbourhoodSpace (X : Type u) [Preorder X] : NeighbourhoodSpace X where
  nbhd _ := ∅
  mono := by intro _ _ _ _ h; exact False.elim h

/-- At every world `x : X`, `(emptyNeighbourhoodSpace X).nbhd x` is empty. -/
@[simp, grind =]
theorem nbhd_emptyNeighbourhoodSpace (X : Type u) [Preorder X] (x : X) :
    (emptyNeighbourhoodSpace X).nbhd x = ∅ := rfl

/-- On `emptyNeighbourhoodSpace X`, the induced upset operator maps every upset `a` to `⊥`. -/
@[simp, grind =]
theorem interiorOp_emptyNeighbourhoodSpace {X : Type u} [Preorder X] (a : Upset X) :
    (emptyNeighbourhoodSpace X).interiorOp a = ⊥ := by
  ext x; simp

/-- `emptyNeighbourhoodSpace X` is vacuously filtered. -/
theorem isFiltered_emptyNeighbourhoodSpace (X : Type u) [Preorder X] :
    (emptyNeighbourhoodSpace X).IsFiltered := by
  intro x U V; simp

/-- `emptyNeighbourhoodSpace X` satisfies the literal three-condition coherence predicate
`IsLiteralCoherent` (`(I_3)`, `(I_1)`, and `(I_2)`). -/
theorem isLiteralCoherent_emptyNeighbourhoodSpace (X : Type u) [Preorder X] :
    (emptyNeighbourhoodSpace X).IsLiteralCoherent :=
  ⟨isFiltered_emptyNeighbourhoodSpace X, fun a => by simp, fun a => by simp⟩

/-- On any nonempty preordered set `X`, `(emptyNeighbourhoodSpace X).interiorOp` fails unit
preservation `(I_4)` and therefore is not an interior operator. -/
theorem not_isInteriorOperator_emptyNeighbourhoodSpace_of_nonempty (X : Type u) [Preorder X]
    [Nonempty X] : ¬ IsInteriorOperator (emptyNeighbourhoodSpace X).interiorOp := by
  intro hInt
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hTop : (⊥ : Upset X) = ⊤ := by simpa using (isInteriorOperator_iff.mp hInt).2.2.2
  have hx₀ : x₀ ∈ (⊥ : Upset X).toSet := by rw [hTop, Upset.toSet_top]; trivial
  simp at hx₀

/-- On `Fin 2`, `(emptyNeighbourhoodSpace (Fin 2)).interiorOp` is not an interior operator despite
`emptyNeighbourhoodSpace (Fin 2)` satisfying `IsLiteralCoherent`. -/
theorem not_isInteriorOperator_emptyNeighbourhoodSpace :
    ¬ IsInteriorOperator (emptyNeighbourhoodSpace (Fin 2)).interiorOp :=
  not_isInteriorOperator_emptyNeighbourhoodSpace_of_nonempty (Fin 2)

/-- On any nonempty preordered set `X`, `emptyNeighbourhoodSpace X` does not arise as the
neighbourhood space induced by any interior preorder frame `F : InteriorPreorderFrame X`. -/
theorem not_exists_interiorPreorderFrame_eq_emptyNeighbourhoodSpace_of_nonempty (X : Type u)
    [Preorder X] [Nonempty X] :
    ¬ ∃ F : InteriorPreorderFrame X,
      ∀ x : X, (emptyNeighbourhoodSpace X).nbhd x =
        {a : Upset X | x ∈ (F.interiorOp a).toSet} := by
  rintro ⟨F, hEq⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hx₀ : (⊤ : Upset X) ∈ ({a : Upset X | x₀ ∈ (F.interiorOp a).toSet} : Set (Upset X)) := by
    simp
  rw [← hEq x₀] at hx₀
  simp at hx₀

/-- On `Fin 2`, no interior preorder frame induces `emptyNeighbourhoodSpace (Fin 2)`, showing that
the translation `σ` is not surjective onto `IsLiteralCoherent` neighbourhood spaces without
`(I_4)`. -/
theorem not_exists_interiorPreorderFrame_eq_emptyNeighbourhoodSpace :
    ¬ ∃ F : InteriorPreorderFrame (Fin 2),
      ∀ x : Fin 2, (emptyNeighbourhoodSpace (Fin 2)).nbhd x =
        {a : Upset (Fin 2) | x ∈ (F.interiorOp a).toSet} :=
  not_exists_interiorPreorderFrame_eq_emptyNeighbourhoodSpace_of_nonempty (Fin 2)

/-- The formula `□(⊥ → p₀)` is a theorem of `iS4h`, yet it is not valid on the `IsLiteralCoherent`
space `emptyNeighbourhoodSpace (Fin 2)`, showing that soundness of `iS4h` requires unit
preservation `(I_4)`. -/
theorem isTheorem_box_bot_imp_and_not_validOn_emptyNeighbourhoodSpace_nat :
    IsProvable (P := ℕ) (.box (.imp .bot (.var 0))) ∧
      ¬ ValidOnNeighbourhoodSpace (emptyNeighbourhoodSpace (Fin 2))
        (.box (.imp .bot (.var 0))) := by
  refine ⟨isTheorem_iff.mpr (Derivable.gen (Derivable.ax (.prop (.a9 0)))), ?_⟩
  rw [validOnNeighbourhoodSpace_box_bot_imp_iff_forall_top_mem_nbhd]
  intro hAll
  have h0 := hAll 0
  simp at h0

/-! ### Mutually Inverse Translations Between Interior Frames and Coherent Neighbourhood Spaces -/

namespace InteriorPreorderFrame

section Translation

variable {X : Type u} [Preorder X]

/-- Underlying neighbourhood space `(X, ≤, N^i)` induced by an interior preorder frame `F`, with
`N^i_x = {a ∈ μ(X) | x ∈ i(a)}`. -/
def toNeighbourhoodSpace (F : InteriorPreorderFrame X) : NeighbourhoodSpace X where
  nbhd x := {a : Upset X | x ∈ (F.interiorOp a).toSet}
  mono := by intro x y hxy a hx; exact (F.interiorOp a).mem_toSet_of_le hxy hx

/-- Pointwise membership in `F.toNeighbourhoodSpace.nbhd x` holds iff `x ∈ (F.interiorOp a).toSet`.
-/
@[simp, grind =]
theorem mem_nbhd_toNeighbourhoodSpace_iff {F : InteriorPreorderFrame X} {x : X} {a : Upset X} :
    a ∈ F.toNeighbourhoodSpace.nbhd x ↔ x ∈ (F.interiorOp a).toSet := Iff.rfl

/-- Explicit set equation for `F.toNeighbourhoodSpace.nbhd x`. -/
theorem nbhd_toNeighbourhoodSpace (F : InteriorPreorderFrame X) (x : X) :
    F.toNeighbourhoodSpace.nbhd x = {a : Upset X | x ∈ (F.interiorOp a).toSet} := rfl

/-- The upset operator `i_{N^i}` of `F.toNeighbourhoodSpace` recovers `F.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_toNeighbourhoodSpace (F : InteriorPreorderFrame X) :
    F.toNeighbourhoodSpace.interiorOp = F.interiorOp := by
  funext a; ext x; simp

/-- `F.toNeighbourhoodSpace` satisfies full unit-preserving coherence. -/
theorem isCoherent_toNeighbourhoodSpace (F : InteriorPreorderFrame X) :
    F.toNeighbourhoodSpace.IsCoherent := by
  rw [NeighbourhoodSpace.isCoherent_iff_isInteriorOperator, F.interiorOp_toNeighbourhoodSpace]
  exact isPositiveInteriorOperator_iff.mp F.isInterior

/-- Translation `σ : F ↦ (X, ≤, N^i)` sending an interior preorder frame `F` to its associated
coherent neighbourhood space. -/
def toCoherentNeighbourhoodSpace (F : InteriorPreorderFrame X) :
    CoherentNeighbourhoodSpace X where
  toNeighbourhoodSpace := F.toNeighbourhoodSpace
  isCoherent := by exact F.isCoherent_toNeighbourhoodSpace

/-- Underlying `NeighbourhoodSpace` of `F.toCoherentNeighbourhoodSpace`. -/
@[simp, grind =]
theorem toNeighbourhoodSpace_toCoherentNeighbourhoodSpace (F : InteriorPreorderFrame X) :
    F.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace = F.toNeighbourhoodSpace := rfl

/-- `F.toCoherentNeighbourhoodSpace` also satisfies literal three-condition coherence. -/
theorem isLiteralCoherent_toCoherentNeighbourhoodSpace (F : InteriorPreorderFrame X) :
    F.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace.IsLiteralCoherent :=
  F.toCoherentNeighbourhoodSpace.isCoherent.isLiteralCoherent

end Translation

end InteriorPreorderFrame

/-- Concrete non-Boolean, non-identity `CoherentNeighbourhoodSpace` on the three-element chain
`Fin 3`, induced by `fin3InteriorFrame`. -/
noncomputable def fin3CoherentNeighbourhoodSpace : CoherentNeighbourhoodSpace (Fin 3) :=
  fin3InteriorFrame.toCoherentNeighbourhoodSpace

/-- Unfolding equation for `fin3CoherentNeighbourhoodSpace`. -/
theorem fin3CoherentNeighbourhoodSpace_def :
    fin3CoherentNeighbourhoodSpace = fin3InteriorFrame.toCoherentNeighbourhoodSpace :=
  rfl

/-- Non-degeneracy witness for `fin3CoherentNeighbourhoodSpace`: the underlying Heyting algebra
`Upset (Fin 3)` fails excluded middle on `fin3MidUpset` (`{1, 2}`), while the induced interior
operator maps `⊤` to `⊤` and sends the nonempty upset `fin3MidUpset` to `⊥ ≠ fin3MidUpset`. -/
theorem fin3CoherentNeighbourhoodSpace_nondegenerate :
    fin3MidUpset ⊔ fin3MidUpsetᶜ ≠ ⊤ ∧
      fin3CoherentNeighbourhoodSpace.toNeighbourhoodSpace.interiorOp ⊤ = ⊤ ∧
      fin3CoherentNeighbourhoodSpace.toNeighbourhoodSpace.interiorOp fin3MidUpset = ⊥ ∧
      fin3MidUpset ∉ fin3CoherentNeighbourhoodSpace.toNeighbourhoodSpace.nbhd 1 := by
  refine ⟨fin3MidUpset_sup_compl_ne_top,
    fin3CoherentNeighbourhoodSpace.isCoherent.interiorOp_top, ?_, ?_⟩
  · change fin3InteriorFrame.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace.interiorOp
      fin3MidUpset = ⊥
    simp [fin3InteriorFrame_apply_mid.1]
  · change fin3MidUpset ∉
      fin3InteriorFrame.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace.nbhd 1
    simp [fin3InteriorFrame_apply_mid.1]

namespace CoherentNeighbourhoodSpace

section Translation

variable {X : Type u} [Preorder X]

/-- Inverse translation `γ : S ↦ (X, ≤, i_N)` sending a coherent neighbourhood space `S` to its
induced interior preorder frame. -/
def toInteriorPreorderFrame (S : CoherentNeighbourhoodSpace X) : InteriorPreorderFrame X where
  interiorOp := S.toNeighbourhoodSpace.interiorOp
  isInterior := by
    exact isPositiveInteriorOperator_iff.mpr
      (NeighbourhoodSpace.isCoherent_iff_isInteriorOperator.mp S.isCoherent)

/-- The interior operator of `S.toInteriorPreorderFrame` is `S.toNeighbourhoodSpace.interiorOp`. -/
@[simp, grind =]
theorem interiorOp_toInteriorPreorderFrame (S : CoherentNeighbourhoodSpace X) :
    S.toInteriorPreorderFrame.interiorOp = S.toNeighbourhoodSpace.interiorOp := rfl

end Translation

end CoherentNeighbourhoodSpace

/-- Left-inverse law `γ(σ(F)) = F`: translating an interior preorder frame to a coherent
neighbourhood space and back recovers `F`. -/
@[simp, grind =]
theorem toInteriorPreorderFrame_toCoherentNeighbourhoodSpace {X : Type u} [Preorder X]
    (F : InteriorPreorderFrame X) :
    F.toCoherentNeighbourhoodSpace.toInteriorPreorderFrame = F := by
  ext a x; simp

/-- Right-inverse law `σ(γ(S)) = S`: translating a coherent neighbourhood space to an interior
preorder frame and back recovers `S` (`N^{i_N} = N`). -/
@[simp, grind =]
theorem toCoherentNeighbourhoodSpace_toInteriorPreorderFrame {X : Type u} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) :
    S.toInteriorPreorderFrame.toCoherentNeighbourhoodSpace = S := by
  ext x a; simp

/-- Fiberwise bijection `InteriorPreorderFrame X ≃ CoherentNeighbourhoodSpace X` over a fixed
preordered set `(X, ≤)`, mediated by `σ` and `γ`. -/
def interiorPreorderFrameEquivCoherentNeighbourhoodSpace (X : Type u) [Preorder X] :
    InteriorPreorderFrame X ≃ CoherentNeighbourhoodSpace X where
  toFun := InteriorPreorderFrame.toCoherentNeighbourhoodSpace
  invFun := CoherentNeighbourhoodSpace.toInteriorPreorderFrame
  left_inv := toInteriorPreorderFrame_toCoherentNeighbourhoodSpace
  right_inv := toCoherentNeighbourhoodSpace_toInteriorPreorderFrame

/-- Forward direction of `interiorPreorderFrameEquivCoherentNeighbourhoodSpace` is
`InteriorPreorderFrame.toCoherentNeighbourhoodSpace`. -/
@[simp, grind =]
theorem interiorPreorderFrameEquivCoherentNeighbourhoodSpace_apply {X : Type u} [Preorder X]
    (F : InteriorPreorderFrame X) :
    interiorPreorderFrameEquivCoherentNeighbourhoodSpace X F =
      F.toCoherentNeighbourhoodSpace := rfl

/-- Inverse direction of `interiorPreorderFrameEquivCoherentNeighbourhoodSpace` is
`CoherentNeighbourhoodSpace.toInteriorPreorderFrame`. -/
@[simp, grind =]
theorem interiorPreorderFrameEquivCoherentNeighbourhoodSpace_symm_apply {X : Type u} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) :
    (interiorPreorderFrameEquivCoherentNeighbourhoodSpace X).symm S =
      S.toInteriorPreorderFrame := rfl

/-- `InteriorPreorderFrame.toCoherentNeighbourhoodSpace` (`σ`) is bijective on every preordered set
`(X, ≤)`. -/
theorem bijective_toCoherentNeighbourhoodSpace (X : Type u) [Preorder X] :
    Function.Bijective (InteriorPreorderFrame.toCoherentNeighbourhoodSpace (X := X)) :=
  (interiorPreorderFrameEquivCoherentNeighbourhoodSpace X).bijective

/-- `CoherentNeighbourhoodSpace.toInteriorPreorderFrame` (`γ`) is bijective on every preordered set
`(X, ≤)`. -/
theorem CoherentNeighbourhoodSpace.bijective_toInteriorPreorderFrame (X : Type u) [Preorder X] :
    Function.Bijective (CoherentNeighbourhoodSpace.toInteriorPreorderFrame (X := X)) :=
  (interiorPreorderFrameEquivCoherentNeighbourhoodSpace X).symm.bijective

/-- Global `Sigma`-level equivalence between the class of all interior preorder frames `(X, ≤, i)`
and the class of all coherent neighbourhood spaces `(X, ≤, N)` in universe `u`. -/
def sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace :
    (Σ (X : Type u) (_ : Preorder X), InteriorPreorderFrame X) ≃
      (Σ (X : Type u) (_ : Preorder X), CoherentNeighbourhoodSpace X) where
  toFun := fun ⟨X, inst, F⟩ =>
    ⟨X, inst, @InteriorPreorderFrame.toCoherentNeighbourhoodSpace X inst F⟩
  invFun := fun ⟨X, inst, S⟩ =>
    ⟨X, inst, @CoherentNeighbourhoodSpace.toInteriorPreorderFrame X inst S⟩
  left_inv := by
    rintro ⟨X, inst, F⟩
    simp [@toInteriorPreorderFrame_toCoherentNeighbourhoodSpace X inst F]
  right_inv := by
    rintro ⟨X, inst, S⟩
    simp [@toCoherentNeighbourhoodSpace_toInteriorPreorderFrame X inst S]

/-- Forward action of `sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace` on `(X, ≤, F)`.
-/
@[simp, grind =]
theorem sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace_apply (X : Type u)
    (inst : Preorder X) (F : @InteriorPreorderFrame X inst) :
    sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace ⟨X, inst, F⟩ =
      ⟨X, inst, @InteriorPreorderFrame.toCoherentNeighbourhoodSpace X inst F⟩ := rfl

/-- Inverse action of `sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace` on `(X, ≤, S)`.
-/
@[simp, grind =]
theorem sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace_symm_apply (X : Type u)
    (inst : Preorder X) (S : @CoherentNeighbourhoodSpace X inst) :
    sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace.symm ⟨X, inst, S⟩ =
      ⟨X, inst, @CoherentNeighbourhoodSpace.toInteriorPreorderFrame X inst S⟩ := rfl

/-- Global bijectivity of the class-level map `(X, ≤, i) ↦ (X, ≤, N^i)` across all preordered sets
in universe `u`. -/
theorem bijective_sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace :
    Function.Bijective (sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace.{u}) :=
  sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace.bijective

/-! ### Valuation Coincidence and Soundness and Completeness for Coherent Neighbourhood Spaces -/

/-- For any interior preorder frame `F` and valuation `v : P → Upset X`, the formula extensions on
`F` and on its associated coherent neighbourhood space `F.toCoherentNeighbourhoodSpace` coincide
for every formula `A`. -/
theorem evalInterior_eq_evalNeighbourhood {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (A : Formula P) :
    evalInterior F v A =
      evalNeighbourhood F.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace v A := by
  induction A with
  | var _ => rfl
  | bot => rfl
  | or _ _ ihB ihC => simp [ihB, ihC]
  | and _ _ ihB ihC => simp [ihB, ihC]
  | imp _ _ ihB ihC => simp [ihB, ihC]
  | box _ ihB => simp [ihB]

/-- Symmetric valuation coincidence: for any coherent neighbourhood space `S` and valuation
`v : P → Upset X`, evaluating `A` on `S` coincides with evaluating `A` on
`S.toInteriorPreorderFrame`. -/
theorem evalNeighbourhood_eq_evalInterior {P : Type u} {X : Type w} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) (v : P → Upset X) (A : Formula P) :
    evalNeighbourhood S.toNeighbourhoodSpace v A =
      evalInterior S.toInteriorPreorderFrame v A := by
  simpa using (evalInterior_eq_evalNeighbourhood S.toInteriorPreorderFrame v A).symm

/-- Worldwise forcing on an interior preorder frame `F` coincides with worldwise forcing on its
associated coherent neighbourhood space `F.toCoherentNeighbourhoodSpace`. -/
theorem forcesInterior_iff_forcesNeighbourhood {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesInterior F v x A ↔
      ForcesNeighbourhood F.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace v x A := by
  rw [forcesInterior_iff, forcesNeighbourhood_iff, evalInterior_eq_evalNeighbourhood]

/-- Worldwise forcing on a coherent neighbourhood space `S` coincides with worldwise forcing on its
associated interior preorder frame `S.toInteriorPreorderFrame`. -/
theorem forcesNeighbourhood_iff_forcesInterior {P : Type u} {X : Type w} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesNeighbourhood S.toNeighbourhoodSpace v x A ↔
      ForcesInterior S.toInteriorPreorderFrame v x A := by
  rw [forcesNeighbourhood_iff, forcesInterior_iff, evalNeighbourhood_eq_evalInterior]

/-- Set-level worldwise forcing on `F` coincides with set-level forcing on
`F.toCoherentNeighbourhoodSpace`. -/
theorem forcesSetInterior_iff_forcesSetNeighbourhood {P : Type u} {X : Type w} [Preorder X]
    (F : InteriorPreorderFrame X) (v : P → Upset X) (x : X) (Γ : Set (Formula P)) :
    ForcesSetInterior F v x Γ ↔
      ForcesSetNeighbourhood F.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace v x Γ := by
  rw [forcesSetInterior_iff, forcesSetNeighbourhood_iff]
  exact forall₂_congr fun B _ => forcesInterior_iff_forcesNeighbourhood F v x B

/-- Set-level worldwise forcing on a coherent neighbourhood space `S` coincides with set-level
forcing on `S.toInteriorPreorderFrame`. -/
theorem forcesSetNeighbourhood_iff_forcesSetInterior {P : Type u} {X : Type w} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) (v : P → Upset X) (x : X) (Γ : Set (Formula P)) :
    ForcesSetNeighbourhood S.toNeighbourhoodSpace v x Γ ↔
      ForcesSetInterior S.toInteriorPreorderFrame v x Γ := by
  rw [forcesSetNeighbourhood_iff, forcesSetInterior_iff]
  exact forall₂_congr fun B _ => forcesNeighbourhood_iff_forcesInterior S v x B

/-- Frame validity on `F` coincides with space validity on `F.toCoherentNeighbourhoodSpace`. -/
theorem validOnInteriorFrame_iff_validOnCoherentNeighbourhoodSpace {P : Type u} {X : Type w}
    [Preorder X] (F : InteriorPreorderFrame X) (A : Formula P) :
    ValidOnInteriorFrame F A ↔
      ValidOnNeighbourhoodSpace F.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace A := by
  rw [validOnInteriorFrame_iff, validOnNeighbourhoodSpace_iff]
  exact forall_congr' fun v => by rw [evalInterior_eq_evalNeighbourhood]

/-- Space validity on a coherent neighbourhood space `S` coincides with frame validity on
`S.toInteriorPreorderFrame`. -/
theorem validOnCoherentNeighbourhoodSpace_iff_validOnInteriorFrame {P : Type u} {X : Type w}
    [Preorder X] (S : CoherentNeighbourhoodSpace X) (A : Formula P) :
    ValidOnNeighbourhoodSpace S.toNeighbourhoodSpace A ↔
      ValidOnInteriorFrame S.toInteriorPreorderFrame A := by
  rw [validOnNeighbourhoodSpace_iff, validOnInteriorFrame_iff]
  exact forall_congr' fun v => by rw [evalNeighbourhood_eq_evalInterior]

/-- Global semantic consequence `Γ ⊩_S A` across the class of all coherent neighbourhood spaces:
for every preordered set `X` and coherent neighbourhood space `S` on `X`, `S` entails `A` from
`Γ`. -/
def CoherentNeighbourhoodEntails {P : Type u} (Γ : Set (Formula P)) (A : Formula P) : Prop :=
  ∀ (X : Type u) [Preorder X] (S : CoherentNeighbourhoodSpace X),
    NeighbourhoodSpaceEntails S.toNeighbourhoodSpace Γ A

/-- Unfolding equation for `CoherentNeighbourhoodEntails`. -/
theorem coherentNeighbourhoodEntails_def {P : Type u} (Γ : Set (Formula P)) (A : Formula P) :
    CoherentNeighbourhoodEntails Γ A =
      (∀ (X : Type u) [Preorder X] (S : CoherentNeighbourhoodSpace X),
        NeighbourhoodSpaceEntails S.toNeighbourhoodSpace Γ A) := rfl

/-- Equivalence characterization of `CoherentNeighbourhoodEntails`. -/
theorem coherentNeighbourhoodEntails_iff {P : Type u} {Γ : Set (Formula P)} {A : Formula P} :
    CoherentNeighbourhoodEntails Γ A ↔
      ∀ (X : Type u) [Preorder X] (S : CoherentNeighbourhoodSpace X),
        NeighbourhoodSpaceEntails S.toNeighbourhoodSpace Γ A := Iff.rfl

/-- Semantic consequence over interior preorder frames coincides unconditionally with semantic
consequence over coherent neighbourhood spaces: `Γ ⊩_i A ↔ Γ ⊩_S A`. -/
theorem interiorEntails_iff_coherentNeighbourhoodEntails {P : Type u} {Γ : Set (Formula P)}
    {A : Formula P} :
    InteriorEntails Γ A ↔ CoherentNeighbourhoodEntails Γ A := by
  rw [interiorEntails_iff, coherentNeighbourhoodEntails_iff]
  constructor
  · intro hInt X _ S v x hΓ
    rw [forcesNeighbourhood_iff_forcesInterior]
    exact hInt X S.toInteriorPreorderFrame v x
      ((forcesSetNeighbourhood_iff_forcesSetInterior S v x Γ).mp hΓ)
  · intro hCoh X _ F v x hΓ
    rw [forcesInterior_iff_forcesNeighbourhood]
    exact hCoh X F.toCoherentNeighbourhoodSpace v x
      ((forcesSetInterior_iff_forcesSetNeighbourhood F v x Γ).mp hΓ)

/-- Universe-polymorphic local soundness of `Derivable` on any coherent neighbourhood space `S`. -/
theorem ForcesNeighbourhood.of_derivable {P : Type u} {X : Type w} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) {Γ : Set (Formula P)} {A : Formula P}
    (hDer : Derivable Γ A) {v : P → Upset X} {x : X}
    (hΓ : ForcesSetNeighbourhood S.toNeighbourhoodSpace v x Γ) :
    ForcesNeighbourhood S.toNeighbourhoodSpace v x A := by
  rw [forcesNeighbourhood_iff_forcesInterior]
  exact ForcesInterior.of_derivable S.toInteriorPreorderFrame hDer
    ((forcesSetNeighbourhood_iff_forcesSetInterior S v x Γ).mp hΓ)

/-- Soundness of the `iS4h` calculus with respect to coherent neighbourhood semantics over any
propositional variable type: `Γ ⊢ A` implies `Γ ⊩_S A`. -/
theorem soundness_coherentNeighbourhood {P : Type u} {Γ : Set (Formula P)} {A : Formula P}
    (hDer : Derivable Γ A) : CoherentNeighbourhoodEntails Γ A :=
  interiorEntails_iff_coherentNeighbourhoodEntails.mp (soundness_interior hDer)

/-- Strong completeness of the `iS4h` calculus with respect to coherent neighbourhood semantics
over an infinite supply of propositional variables: `Γ ⊩_S A` implies `Γ ⊢ A`. -/
theorem completeness_coherentNeighbourhood {P : Type u} [Infinite P] {Γ : Set (Formula P)}
    {A : Formula P} (hEnt : CoherentNeighbourhoodEntails Γ A) : Derivable Γ A :=
  completeness_interior (interiorEntails_iff_coherentNeighbourhoodEntails.mpr hEnt)

/-- Soundness and strong completeness of `iS4h` with respect to coherent neighbourhood semantics:
`Derivable Γ A ↔ CoherentNeighbourhoodEntails Γ A`. -/
theorem derivable_iff_coherentNeighbourhoodEntails {P : Type u} [Infinite P]
    {Γ : Set (Formula P)} {A : Formula P} :
    Derivable Γ A ↔ CoherentNeighbourhoodEntails Γ A :=
  derivable_iff_interiorEntails.trans interiorEntails_iff_coherentNeighbourhoodEntails

/-- Three-way soundness and completeness chain `Γ ⊢ A ↔ Γ ⊩_i A ↔ Γ ⊩_S A` connecting `iS4h`
derivability, interior preorder consequence, and coherent neighbourhood consequence. -/
theorem soundness_and_completeness_coherentNeighbourhood {P : Type u} [Infinite P]
    {Γ : Set (Formula P)} {A : Formula P} :
    (Derivable Γ A ↔ InteriorEntails Γ A) ∧
      (InteriorEntails Γ A ↔ CoherentNeighbourhoodEntails Γ A) :=
  ⟨derivable_iff_interiorEntails, interiorEntails_iff_coherentNeighbourhoodEntails⟩

/-- Unconditional specialization of coherent neighbourhood soundness and completeness to countably
infinite propositional variables `ℕ`. -/
theorem derivable_iff_coherentNeighbourhoodEntails_nat (Γ : Set (Formula ℕ)) (A : Formula ℕ) :
    Derivable Γ A ↔ CoherentNeighbourhoodEntails Γ A :=
  derivable_iff_coherentNeighbourhoodEntails

/-- Unconditional specialization of the three-way soundness and completeness chain
`Γ ⊢ A ↔ Γ ⊩_i A ↔ Γ ⊩_S A` to `Formula ℕ`. -/
theorem soundness_and_completeness_coherentNeighbourhood_nat (Γ : Set (Formula ℕ))
    (A : Formula ℕ) :
    (Derivable Γ A ↔ InteriorEntails Γ A) ∧
      (InteriorEntails Γ A ↔ CoherentNeighbourhoodEntails Γ A) :=
  soundness_and_completeness_coherentNeighbourhood

end Papers.arxiv_2608_18947
