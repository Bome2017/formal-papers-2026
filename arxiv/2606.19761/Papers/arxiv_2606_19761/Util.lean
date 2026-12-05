module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Utility Types and Choice Helpers for Hybrid Logic $L(\forall)$

Provides type-level logical equivalence `TypeIff` (with infix `⇔`) for proof-relevant biconditionals
between derivation types, together with the noncomputable choice eliminator `choice_intro`.

## Main declarations

- `Papers.arxiv_2606_19761.TypeIff`, `TypeIff.intro`, `TypeIff.mp`, `TypeIff.mpr`,
  `TypeIff.refl`, `TypeIff.trans`: type-level bidirectional implication.
- `Papers.arxiv_2606_19761.choice_intro`: dependent eliminator for `Exists.choose`.

## Source correspondence

- `lean-listings/Hybrid-Util.lean` (`TypeIff`, `choice_intro`);
  textbook `Prop`-tautology and `List.Pairwise` utilities from the source are replaced directly by
  standard `Mathlib` lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

universe u v w

/-- Type-level bidirectional implication between two types `a : Type u` and `b : Type v`. -/
def TypeIff (a : Type u) (b : Type v) : Type (max u v) := Prod (a → b) (b → a)

/-- Scoped notation `a ⇔ b` for type-level bidirectional implication `TypeIff a b`. -/
scoped infixr:25 " ⇔ " => TypeIff

/-- Construct a `TypeIff` from forward and backward maps. -/
def TypeIff.intro (a : Type u) (b : Type v) : (a → b) → (b → a) → TypeIff a b := Prod.mk

/-- Forward projection of a `TypeIff`. -/
def TypeIff.mp {a : Type u} {b : Type v} (p : TypeIff a b) : a → b := p.1

/-- Backward projection of a `TypeIff`. -/
def TypeIff.mpr {a : Type u} {b : Type v} (p : TypeIff a b) : b → a := p.2

/-- Reflexivity of `TypeIff`. -/
def TypeIff.refl {a : Type u} : TypeIff a a := TypeIff.intro a a id id

/-- Transitivity of `TypeIff`. -/
def TypeIff.trans {a : Type u} {b : Type v} {c : Type w}
    (h1 : TypeIff a b) (h2 : TypeIff b c) : TypeIff a c :=
  TypeIff.intro a c (fun h ↦ h2.mp (h1.mp h)) (fun h ↦ h1.mpr (h2.mpr h))

/-- Dependent eliminator extracting a property of `P.choose` from a proof for every witness. -/
noncomputable def choice_intro {α : Sort v} (q : α → Sort u) (p : α → Prop) (P : ∃ a, p a) :
    (∀ a, p a → q a) → q P.choose :=
  fun h ↦ h P.choose P.choose_spec

end Papers.arxiv_2606_19761
