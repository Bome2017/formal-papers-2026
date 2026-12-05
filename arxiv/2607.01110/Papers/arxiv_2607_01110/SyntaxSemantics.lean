module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Burrieza, "Definability of
   Functional Properties in the Basic Modal-Temporal Language over Ordered Frames",
   arXiv:2607.01110 (v1), https://arxiv.org/abs/2607.01110. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# The Language $L_{T\times W}$: Preliminaries, Syntax, Functional Frames, and Models

This module formalizes Sections 2.1, 2.2, 2.3 (Definitions 2.1–2.2 and Remark 2.3), and 2.4 of
Alfredo Burrieza, *"Definability of Functional Properties in the Basic Modal-Temporal Language
over Ordered Frames"* (`arXiv:2607.01110v1`):

- **Section 2.1 (Notation and Order-Theoretic Preliminaries)**: relational image and preimage sets
  $R(a)$, $R^{-1}(a)$, irreflexive core $R^\bullet(a) = R(a) \setminus \{a\}$, upward and downward
  segments $a\!\uparrow$, $a\!\uparrow^\ast$, $a\!\downarrow$, $a\!\downarrow^\ast$ and their set
  extensions $X\!\uparrow$, $X\!\uparrow^\ast$, $X\!\downarrow$, $X\!\downarrow^\ast$, the five
  order types ($\mathsf{PRE}$, $\mathsf{sPRE}$, $\mathsf{PO}$, $\mathsf{LO}$, $\mathsf{sLO}$), and
  the nine functional properties of partial functions (totality, non-totality, injectivity,
  surjectivity, monotonicity, strict monotonicity, antitonicity, strict antitonicity, constancy).
- **Section 2.2 (Syntax)**: formulas of the basic modal-temporal language $L_{T\times W}$ with
  primitive connectives $\bot, p, \to, \square, G, H$ and derived connectives
  $\top, \neg, \land, \lor, \leftrightarrow, \lozenge, F, P$, together with the defining schemas
  studied across the paper.
- **Section 2.3 (Functional Frames and Coordinates)**: general functional frames
  $\Sigma = (W, \mathcal{T}, \mathcal{F})$ (`FunctionalFrame`), combined domain
  $\mathrm{Dom}(\mathcal{F}_w)$ (`FunctionalFrame.fwDom`), coordinates
  $\mathrm{Coord}_\Sigma = \biguplus_{w \in W} T_w$ (`FunctionalFrame.Coord`), and aggregate images
  $\mathcal{F}_w(X)$ (`FunctionalFrame.fwImage`).
- **Section 2.4 (Functional Models and Truth)**: functional models $\mathcal{M} = (\Sigma, h)$
  (`FunctionalModel`), the standard ($G, H$) and strict ($G^\ast, H^\ast$) temporal interpretations
  (`TemporalSem`, `Formula.truthSet`), their coincidence on irreflexive frames
  (`truthSet_standard_eq_strict_of_irrefl`), satisfaction (`Formula.Satisfies`), model validity
  (`Formula.ValidInModel`), frame validity (`Formula.ValidInFrame`), and universal validity
  (`Formula.Valid`).

## Main declarations

- `Papers.arxiv_2607_01110.relImage`, `Papers.arxiv_2607_01110.relPreimage`,
  `Papers.arxiv_2607_01110.irreflCore`, `Papers.arxiv_2607_01110.strictSucc`,
  `Papers.arxiv_2607_01110.strictPred`, `Papers.arxiv_2607_01110.weakSucc`,
  `Papers.arxiv_2607_01110.weakPred`, `Papers.arxiv_2607_01110.setWeakSucc`,
  `Papers.arxiv_2607_01110.setStrictSucc`, `Papers.arxiv_2607_01110.setWeakPred`,
  `Papers.arxiv_2607_01110.setStrictPred`
- `Papers.arxiv_2607_01110.OrderType`, `Papers.arxiv_2607_01110.FuncProp`
- `Papers.arxiv_2607_01110.Formula`, `Papers.arxiv_2607_01110.FunctionalFrame`,
  `Papers.arxiv_2607_01110.FunctionalModel`, `Papers.arxiv_2607_01110.TemporalSem`
- `Papers.arxiv_2607_01110.Formula.truthSet`, `Papers.arxiv_2607_01110.Formula.Satisfies`,
  `Papers.arxiv_2607_01110.Formula.ValidInModel`,
  `Papers.arxiv_2607_01110.Formula.ValidInFrame`, `Papers.arxiv_2607_01110.Formula.Valid`
- `Papers.arxiv_2607_01110.Formula.truthSet_standard_eq_strict_of_irrefl`,
  `Papers.arxiv_2607_01110.Formula.validInFrame_strict_reflClosure_iff`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - `\label{sec:functional-frames}`,
    `\label{suc-models}`
  - `\label{definition1}` (`FunctionalFrame`), `\label{coordenadas}` (`FunctionalFrame.fwDom`,
    `FunctionalFrame.Coord`), `\label{remark1}` (`FunctionalFrame.fwImage`,
    `FunctionalFrame.disjoint_singleFuncImage`)
  - `\label{interpretation}` (`FunctionalModel`, `Formula.truthSet`)

## Formalization Notes

None in the sections formalized in this file.
-/

@[expose] public section

namespace Papers.arxiv_2607_01110

open Set

/-! ### Section 2.1: Relational and Order-Theoretic Preliminaries -/

section RelationalPreliminaries

variable {α : Type*} (R : α → α → Prop)

/-- Set of $R$-images (successors) $R(a) := \{a' \in A \mid (a, a') \in R\}$. -/
def relImage (a : α) : Set α := {a' | R a a'}

/-- Set of $R$-preimages (predecessors) $R^{-1}(a) := \{a' \in A \mid (a', a) \in R\}$. -/
def relPreimage (a : α) : Set α := {a' | R a' a}

/-- The irreflexive core $R^\bullet$ of a binary relation $R$, relating $a$ to $a'$ iff
$R(a, a')$ and $a' \neq a$. -/
def irreflCore (a a' : α) : Prop := R a a' ∧ a' ≠ a

/-- Strict upper segment / irreflexive successor set
$a\!\uparrow^\ast = R^\bullet(a) = R(a) \setminus \{a\}$. -/
def strictSucc (a : α) : Set α := {a' | R a a' ∧ a' ≠ a}

/-- Strict lower segment / irreflexive predecessor set
$a\!\downarrow^\ast = (R^\bullet)^{-1}(a) = R^{-1}(a) \setminus \{a\}$. -/
def strictPred (a : α) : Set α := {a' | R a' a ∧ a' ≠ a}

/-- Weak upper segment $a\!\uparrow := a\!\uparrow^\ast \cup \{a\}$. -/
def weakSucc (a : α) : Set α := strictSucc R a ∪ {a}

/-- Weak lower segment $a\!\downarrow := a\!\downarrow^\ast \cup \{a\}$. -/
def weakPred (a : α) : Set α := strictPred R a ∪ {a}

/-- Set-lifted weak upper segment $X\!\uparrow := \bigcup_{a \in X} a\!\uparrow$. -/
def setWeakSucc (X : Set α) : Set α := ⋃ a ∈ X, weakSucc R a

/-- Set-lifted strict upper segment $X\!\uparrow^\ast := \bigcup_{a \in X} a\!\uparrow^\ast$. -/
def setStrictSucc (X : Set α) : Set α := ⋃ a ∈ X, strictSucc R a

/-- Set-lifted weak lower segment $X\!\downarrow := \bigcup_{a \in X} a\!\downarrow$. -/
def setWeakPred (X : Set α) : Set α := ⋃ a ∈ X, weakPred R a

/-- Set-lifted strict lower segment
$X\!\downarrow^\ast := \bigcup_{a \in X} a\!\downarrow^\ast$. -/
def setStrictPred (X : Set α) : Set α := ⋃ a ∈ X, strictPred R a

@[simp]
lemma mem_relImage {a a' : α} : a' ∈ relImage R a ↔ R a a' := Iff.rfl

@[simp]
lemma mem_relPreimage {a a' : α} : a' ∈ relPreimage R a ↔ R a' a := Iff.rfl

@[simp]
lemma irreflCore_iff {a a' : α} : irreflCore R a a' ↔ R a a' ∧ a' ≠ a := Iff.rfl

@[simp]
lemma mem_strictSucc {a a' : α} : a' ∈ strictSucc R a ↔ R a a' ∧ a' ≠ a := Iff.rfl

@[simp]
lemma mem_strictPred {a a' : α} : a' ∈ strictPred R a ↔ R a' a ∧ a' ≠ a := Iff.rfl

@[simp]
lemma mem_weakSucc {a a' : α} : a' ∈ weakSucc R a ↔ R a a' ∨ a' = a := by
  simp only [weakSucc, mem_union, mem_strictSucc, mem_singleton_iff]; tauto

@[simp]
lemma mem_weakPred {a a' : α} : a' ∈ weakPred R a ↔ R a' a ∨ a' = a := by
  simp only [weakPred, mem_union, mem_strictPred, mem_singleton_iff]; tauto

@[simp]
lemma mem_setWeakSucc {X : Set α} {b : α} :
    b ∈ setWeakSucc R X ↔ ∃ a ∈ X, b ∈ weakSucc R a := by
  simp only [setWeakSucc, mem_iUnion, exists_prop]

@[simp]
lemma mem_setStrictSucc {X : Set α} {b : α} :
    b ∈ setStrictSucc R X ↔ ∃ a ∈ X, b ∈ strictSucc R a := by
  simp only [setStrictSucc, mem_iUnion, exists_prop]

@[simp]
lemma mem_setWeakPred {X : Set α} {b : α} :
    b ∈ setWeakPred R X ↔ ∃ a ∈ X, b ∈ weakPred R a := by
  simp only [setWeakPred, mem_iUnion, exists_prop]

@[simp]
lemma mem_setStrictPred {X : Set α} {b : α} :
    b ∈ setStrictPred R X ↔ ∃ a ∈ X, b ∈ strictPred R a := by
  simp only [setStrictPred, mem_iUnion, exists_prop]

/-- $R^\bullet(a) = R(a) \setminus \{a\}$. -/
lemma strictSucc_eq_diff (a : α) : strictSucc R a = relImage R a \ {a} := rfl

/-- $(R^\bullet)^{-1}(a) = R^{-1}(a) \setminus \{a\}$. -/
lemma strictPred_eq_diff (a : α) : strictPred R a = relPreimage R a \ {a} := rfl

/-- $a\!\uparrow = a\!\uparrow^\ast \cup \{a\}$. -/
lemma weakSucc_eq_strictSucc_union_singleton (a : α) :
    weakSucc R a = strictSucc R a ∪ {a} := rfl

/-- $a\!\downarrow = a\!\downarrow^\ast \cup \{a\}$. -/
lemma weakPred_eq_strictPred_union_singleton (a : α) :
    weakPred R a = strictPred R a ∪ {a} := rfl

lemma self_mem_weakSucc (a : α) : a ∈ weakSucc R a := (mem_weakSucc R).mpr (Or.inr rfl)

lemma self_mem_weakPred (a : α) : a ∈ weakPred R a := (mem_weakPred R).mpr (Or.inr rfl)

lemma self_notMem_strictSucc (a : α) : a ∉ strictSucc R a := by simp

lemma self_notMem_strictPred (a : α) : a ∉ strictPred R a := by simp

@[simp]
lemma setWeakSucc_empty : setWeakSucc R ∅ = ∅ := by ext; simp

@[simp]
lemma setStrictSucc_empty : setStrictSucc R ∅ = ∅ := by ext; simp

@[simp]
lemma setWeakPred_empty : setWeakPred R ∅ = ∅ := by ext; simp

@[simp]
lemma setStrictPred_empty : setStrictPred R ∅ = ∅ := by ext; simp

@[simp]
lemma setWeakSucc_singleton (a : α) : setWeakSucc R {a} = weakSucc R a := by ext; simp

@[simp]
lemma setStrictSucc_singleton (a : α) : setStrictSucc R {a} = strictSucc R a := by ext; simp

@[simp]
lemma setWeakPred_singleton (a : α) : setWeakPred R {a} = weakPred R a := by ext; simp

@[simp]
lemma setStrictPred_singleton (a : α) : setStrictPred R {a} = strictPred R a := by ext; simp

lemma setWeakSucc_union (X Y : Set α) :
    setWeakSucc R (X ∪ Y) = setWeakSucc R X ∪ setWeakSucc R Y := by
  ext; simp only [mem_setWeakSucc, mem_union]; grind

lemma setStrictSucc_union (X Y : Set α) :
    setStrictSucc R (X ∪ Y) = setStrictSucc R X ∪ setStrictSucc R Y := by
  ext; simp only [mem_setStrictSucc, mem_union]; grind

lemma setWeakPred_union (X Y : Set α) :
    setWeakPred R (X ∪ Y) = setWeakPred R X ∪ setWeakPred R Y := by
  ext; simp only [mem_setWeakPred, mem_union]; grind

lemma setStrictPred_union (X Y : Set α) :
    setStrictPred R (X ∪ Y) = setStrictPred R X ∪ setStrictPred R Y := by
  ext; simp only [mem_setStrictPred, mem_union]; grind

/-- When $R$ is reflexive, $R(a) = a\!\uparrow$. -/
lemma weakSucc_eq_relImage_of_refl (hrefl : ∀ x, R x x) (a : α) :
    weakSucc R a = relImage R a := by
  ext a'; simp only [mem_weakSucc, mem_relImage]
  exact ⟨fun h ↦ h.elim id fun hEq ↦ hEq ▸ hrefl a, Or.inl⟩

/-- When $R$ is reflexive, $R^{-1}(a) = a\!\downarrow$. -/
lemma weakPred_eq_relPreimage_of_refl (hrefl : ∀ x, R x x) (a : α) :
    weakPred R a = relPreimage R a := by
  ext a'; simp only [mem_weakPred, mem_relPreimage]
  exact ⟨fun h ↦ h.elim id fun hEq ↦ hEq ▸ hrefl a, Or.inl⟩

/-- When $R$ is irreflexive, $R(a) = R^\bullet(a) = a\!\uparrow^\ast$. -/
lemma strictSucc_eq_relImage_of_irrefl (hirrefl : ∀ x, ¬ R x x) (a : α) :
    strictSucc R a = relImage R a := by
  ext a'; simp only [mem_strictSucc, mem_relImage, and_iff_left_iff_imp]
  intro hR hEq; exact hirrefl a (hEq ▸ hR)

/-- When $R$ is irreflexive, $R^{-1}(a) = (R^\bullet)^{-1}(a) = a\!\downarrow^\ast$. -/
lemma strictPred_eq_relPreimage_of_irrefl (hirrefl : ∀ x, ¬ R x x) (a : α) :
    strictPred R a = relPreimage R a := by
  ext a'; simp only [mem_strictPred, mem_relPreimage, and_iff_left_iff_imp]
  intro hR hEq; exact hirrefl a (hEq ▸ hR)

/-- Reflexive closure of a binary relation $R$, used in Convention (RC). -/
def reflClosureRel (a a' : α) : Prop := R a a' ∨ a' = a

@[simp]
lemma reflClosureRel_iff {a a' : α} : reflClosureRel R a a' ↔ R a a' ∨ a' = a := Iff.rfl

@[simp]
lemma strictSucc_reflClosureRel (a : α) :
    strictSucc (reflClosureRel R) a = strictSucc R a := by
  ext a'; simp only [mem_strictSucc, reflClosureRel_iff]; tauto

@[simp]
lemma strictPred_reflClosureRel (a : α) :
    strictPred (reflClosureRel R) a = strictPred R a := by
  ext a'; simp only [mem_strictPred, reflClosureRel_iff]; tauto

@[simp]
lemma weakSucc_reflClosureRel (a : α) :
    weakSucc (reflClosureRel R) a = weakSucc R a := by
  ext a'; simp only [mem_weakSucc, reflClosureRel_iff]; tauto

@[simp]
lemma weakPred_reflClosureRel (a : α) :
    weakPred (reflClosureRel R) a = weakPred R a := by
  ext a'; simp only [mem_weakPred, reflClosureRel_iff]; tauto

end RelationalPreliminaries

/-! ### Order Types ($\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}, \mathsf{LO}, \mathsf{sLO}$) -/

/-- A binary relation $R$ is a preorder ($\mathsf{PRE}$) if it is reflexive and transitive. -/
def IsPreorderRel {α : Type*} (R : α → α → Prop) : Prop :=
  (∀ x, R x x) ∧ ∀ x y z, R x y → R y z → R x z

/-- A binary relation $R$ is a strict preorder ($\mathsf{sPRE}$) if it is irreflexive and
transitive. -/
def IsStrictPreorderRel {α : Type*} (R : α → α → Prop) : Prop :=
  (∀ x, ¬ R x x) ∧ ∀ x y z, R x y → R y z → R x z

/-- A binary relation $R$ is a partial order ($\mathsf{PO}$) if it is a preorder and
antisymmetric. -/
def IsPartialOrderRel {α : Type*} (R : α → α → Prop) : Prop :=
  IsPreorderRel R ∧ ∀ x y, R x y → R y x → x = y

/-- A binary relation $R$ is a linear order ($\mathsf{LO}$) if it is a partial order and total. -/
def IsLinearOrderRel {α : Type*} (R : α → α → Prop) : Prop :=
  IsPartialOrderRel R ∧ ∀ x y, R x y ∨ R y x

/-- A binary relation $R$ is a strict linear order ($\mathsf{sLO}$) if it is a strict preorder
and satisfies trichotomy. -/
def IsStrictLinearOrderRel {α : Type*} (R : α → α → Prop) : Prop :=
  IsStrictPreorderRel R ∧ ∀ x y, R x y ∨ x = y ∨ R y x

/-- Common connectivity condition of linear and strict linear orders: any two distinct elements
are comparable under $R$. -/
def IsLinearConnectedRel {α : Type*} (R : α → α → Prop) : Prop :=
  ∀ x y, x ≠ y → R x y ∨ R y x

/-- The five order types studied in the paper:
$\mathsf{PRE}$ (preorder), $\mathsf{sPRE}$ (strict preorder), $\mathsf{PO}$ (partial order),
$\mathsf{LO}$ (linear order), and $\mathsf{sLO}$ (strict linear order). -/
inductive OrderType : Type
  | PRE
  | sPRE
  | PO
  | LO
  | sLO
  deriving DecidableEq, Repr

/-- Predicate asserting that a binary relation $R$ on $\alpha$ has order type $\mathsf{O}$. -/
def OrderType.Satisfies (O : OrderType) {α : Type*} (R : α → α → Prop) : Prop :=
  match O with
  | .PRE => IsPreorderRel R
  | .sPRE => IsStrictPreorderRel R
  | .PO => IsPartialOrderRel R
  | .LO => IsLinearOrderRel R
  | .sLO => IsStrictLinearOrderRel R

/-- Whether an order type $\mathsf{O}$ is reflexive ($\mathsf{PRE}, \mathsf{PO}, \mathsf{LO}$). -/
def OrderType.IsReflexiveType : OrderType → Bool
  | .PRE | .PO | .LO => true
  | .sPRE | .sLO => false

/-- Whether an order type $\mathsf{O}$ is linear ($\mathsf{LO}, \mathsf{sLO}$). -/
def OrderType.IsLinearType : OrderType → Bool
  | .LO | .sLO => true
  | .PRE | .sPRE | .PO => false

lemma IsLinearOrderRel.isPartialOrderRel {α : Type*} {R : α → α → Prop}
    (h : IsLinearOrderRel R) : IsPartialOrderRel R := h.1

lemma IsPartialOrderRel.isPreorderRel {α : Type*} {R : α → α → Prop}
    (h : IsPartialOrderRel R) : IsPreorderRel R := h.1

lemma IsStrictLinearOrderRel.isStrictPreorderRel {α : Type*} {R : α → α → Prop}
    (h : IsStrictLinearOrderRel R) : IsStrictPreorderRel R := h.1

lemma IsLinearOrderRel.isLinearConnectedRel {α : Type*} {R : α → α → Prop}
    (h : IsLinearOrderRel R) : IsLinearConnectedRel R := fun x y _ ↦ h.2 x y

lemma IsStrictLinearOrderRel.isLinearConnectedRel {α : Type*} {R : α → α → Prop}
    (h : IsStrictLinearOrderRel R) : IsLinearConnectedRel R := by
  intro x y hne
  rcases h.2 x y with hxy | rfl | hyx
  · exact Or.inl hxy
  · exact (hne rfl).elim
  · exact Or.inr hyx

lemma OrderType.Satisfies.toIsLinearConnectedRel {O : OrderType} {α : Type*} {R : α → α → Prop}
    (hO : O = .LO ∨ O = .sLO) (hR : O.Satisfies R) : IsLinearConnectedRel R := by
  rcases hO with rfl | rfl
  · exact hR.isLinearConnectedRel
  · exact hR.isLinearConnectedRel

lemma OrderType.Satisfies.refl {O : OrderType} {α : Type*} {R : α → α → Prop}
    (hO : O = .PRE ∨ O = .PO ∨ O = .LO) (hR : O.Satisfies R) (x : α) : R x x := by
  rcases hO with rfl | rfl | rfl
  · exact hR.1 x
  · exact hR.1.1 x
  · exact hR.1.1.1 x

lemma OrderType.Satisfies.irrefl {O : OrderType} {α : Type*} {R : α → α → Prop}
    (hO : O = .sPRE ∨ O = .sLO) (hR : O.Satisfies R) (x : α) : ¬ R x x := by
  rcases hO with rfl | rfl
  · exact hR.1 x
  · exact hR.1.1 x

lemma IsLinearConnectedRel.mem_strictPred_union_strictSucc_iff {α : Type*} {R : α → α → Prop}
    (hconn : IsLinearConnectedRel R) {a a' : α} :
    a' ∈ strictPred R a ∪ strictSucc R a ↔ a' ≠ a := by
  simp only [mem_union, mem_strictPred, mem_strictSucc]
  constructor
  · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
  · intro hne
    rcases hconn a' a hne with ha'a | haa'
    · exact Or.inl ⟨ha'a, hne⟩
    · exact Or.inr ⟨haa', hne⟩

lemma IsLinearConnectedRel.strictPred_union_weakSucc_eq_univ {α : Type*} {R : α → α → Prop}
    (hconn : IsLinearConnectedRel R) (a : α) :
    strictPred R a ∪ weakSucc R a = univ := by
  ext a'
  simp only [mem_union, mem_strictPred, mem_weakSucc, mem_univ, iff_true]
  by_cases h : a' = a
  · exact Or.inr (Or.inr h)
  · rcases hconn a' a h with ha'a | haa'
    · exact Or.inl ⟨ha'a, h⟩
    · exact Or.inr (Or.inl haa')

lemma IsStrictPreorderRel.isPartialOrderRel_reflClosureRel {α : Type*} {R : α → α → Prop}
    (h : IsStrictPreorderRel R) : IsPartialOrderRel (reflClosureRel R) := by
  refine ⟨⟨fun x ↦ Or.inr rfl, ?_⟩, ?_⟩
  · rintro x y z (hxy | rfl) (hyz | rfl)
    · exact Or.inl (h.2 x y z hxy hyz)
    · exact Or.inl hxy
    · exact Or.inl hyz
    · exact Or.inr rfl
  · rintro x y (hxy | rfl) (hyx | hEq)
    · exact (h.1 x (h.2 x y x hxy hyx)).elim
    · exact hEq
    · rfl
    · rfl

lemma IsStrictPreorderRel.isPreorderRel_reflClosureRel {α : Type*} {R : α → α → Prop}
    (h : IsStrictPreorderRel R) : IsPreorderRel (reflClosureRel R) :=
  h.isPartialOrderRel_reflClosureRel.isPreorderRel

lemma IsStrictLinearOrderRel.isLinearOrderRel_reflClosureRel {α : Type*} {R : α → α → Prop}
    (h : IsStrictLinearOrderRel R) : IsLinearOrderRel (reflClosureRel R) := by
  refine ⟨h.1.isPartialOrderRel_reflClosureRel, fun x y ↦ ?_⟩
  rcases h.2 x y with hxy | rfl | hyx
  · exact Or.inl (Or.inl hxy)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl hyx)

/-! ### Nine Functional Properties of Partial Functions -/

section FunctionalProperties

variable {A B : Type*} (R_A : A → A → Prop) (R_B : B → B → Prop) (f : A →. B)

/-- A partial function $f : A \rightharpoonup B$ is *total* if $\mathrm{Dom}(f) = A$. -/
def IsTotalPFun : Prop := f.Dom = univ

/-- A partial function $f : A \rightharpoonup B$ is *non-total* if $\mathrm{Dom}(f) \neq A$. -/
def IsNonTotalPFun : Prop := f.Dom ≠ univ

/-- A partial function $f : A \rightharpoonup B$ is *injective* if distinct elements in its domain
have distinct images. -/
def IsInjectivePFun : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b : B⦄, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂

/-- A partial function $f : A \rightharpoonup B$ is *surjective* if $\mathrm{Ran}(f) = B$. -/
def IsSurjectivePFun : Prop := f.ran = univ

/-- A partial function $f : A \rightharpoonup B$ between ordered sets is *increasing*
(monotonic) if whenever $a_1, a_2 \in \mathrm{Dom}(f)$ satisfy $a_2 \in a_1\!\uparrow^\ast$,
their images satisfy $f(a_2) \in f(a_1)\!\uparrow$. -/
def IsIncreasingPFun : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
    b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ weakSucc R_B b₁

/-- A partial function $f : A \rightharpoonup B$ between ordered sets is *decreasing*
(antitone) if whenever $a_1, a_2 \in \mathrm{Dom}(f)$ satisfy $a_2 \in a_1\!\uparrow^\ast$,
their images satisfy $f(a_2) \in f(a_1)\!\downarrow$. -/
def IsDecreasingPFun : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
    b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ weakPred R_B b₁

/-- A partial function $f : A \rightharpoonup B$ between ordered sets is *strictly increasing*
(strictly monotonic) if whenever $a_1, a_2 \in \mathrm{Dom}(f)$ satisfy
$a_2 \in a_1\!\uparrow^\ast$, their images satisfy $f(a_2) \in f(a_1)\!\uparrow^\ast$. -/
def IsStrictlyIncreasingPFun : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
    b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ strictSucc R_B b₁

/-- A partial function $f : A \rightharpoonup B$ between ordered sets is *strictly decreasing*
(strictly antitone) if whenever $a_1, a_2 \in \mathrm{Dom}(f)$ satisfy
$a_2 \in a_1\!\uparrow^\ast$, their images satisfy $f(a_2) \in f(a_1)\!\downarrow^\ast$. -/
def IsStrictlyDecreasingPFun : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
    b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ strictPred R_B b₁

/-- A partial function $f : A \rightharpoonup B$ is *constant* if all elements of its domain map
to the same value. -/
def IsConstantPFun : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, b₁ ∈ f a₁ → b₂ ∈ f a₂ → b₁ = b₂

/-- Enumeration of the nine functional properties investigated in the paper. -/
inductive FuncProp : Type
  | totality
  | nonTotality
  | injectivity
  | surjectivity
  | monotonicity
  | strictMonotonicity
  | antitonicity
  | strictAntitonicity
  | constancy
  deriving DecidableEq, Repr

/-- Evaluation of a functional property $P$ on a partial function $f : A \rightharpoonup B$
between $(A, R_A)$ and $(B, R_B)$. -/
def FuncProp.Holds (P : FuncProp) {A B : Type*}
    (R_A : A → A → Prop) (R_B : B → B → Prop) (f : A →. B) : Prop :=
  match P with
  | .totality => IsTotalPFun f
  | .nonTotality => IsNonTotalPFun f
  | .injectivity => IsInjectivePFun f
  | .surjectivity => IsSurjectivePFun f
  | .monotonicity => IsIncreasingPFun R_A R_B f
  | .strictMonotonicity => IsStrictlyIncreasingPFun R_A R_B f
  | .antitonicity => IsDecreasingPFun R_A R_B f
  | .strictAntitonicity => IsStrictlyDecreasingPFun R_A R_B f
  | .constancy => IsConstantPFun f

lemma isTotalPFun_iff_forall : IsTotalPFun f ↔ ∀ a : A, a ∈ f.Dom := by
  simp [IsTotalPFun, eq_univ_iff_forall]

lemma isNonTotalPFun_iff_not_isTotalPFun : IsNonTotalPFun f ↔ ¬ IsTotalPFun f := Iff.rfl

lemma isNonTotalPFun_iff_exists : IsNonTotalPFun f ↔ ∃ a : A, a ∉ f.Dom := by
  simp [IsNonTotalPFun, eq_univ_iff_forall]

lemma isSurjectivePFun_iff_forall : IsSurjectivePFun f ↔ ∀ b : B, ∃ a : A, b ∈ f a := by
  simp [IsSurjectivePFun, PFun.ran, eq_univ_iff_forall]

/-- On reflexive relations, `IsIncreasingPFun` is equivalent to standard order preservation
$R_A(a_1, a_2) \Rightarrow R_B(b_1, b_2)$. -/
lemma isIncreasingPFun_iff_of_refl (hB : ∀ b, R_B b b) :
    IsIncreasingPFun R_A R_B f ↔
      ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, b₁ ∈ f a₁ → b₂ ∈ f a₂ → R_A a₁ a₂ → R_B b₁ b₂ := by
  constructor
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ hR
    by_cases hEq : a₂ = a₁
    · subst hEq; cases Part.mem_unique hb₁ hb₂; exact hB b₁
    · rcases (mem_weakSucc R_B).mp (h hb₁ hb₂ ⟨hR, hEq⟩) with hRB | rfl
      · exact hRB
      · exact hB b₂
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ⟨hR, _⟩
    exact (mem_weakSucc R_B).mpr (Or.inl (h hb₁ hb₂ hR))

/-- On reflexive relations, `IsDecreasingPFun` is equivalent to standard order reversal
$R_A(a_1, a_2) \Rightarrow R_B(b_2, b_1)$. -/
lemma isDecreasingPFun_iff_of_refl (hB : ∀ b, R_B b b) :
    IsDecreasingPFun R_A R_B f ↔
      ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, b₁ ∈ f a₁ → b₂ ∈ f a₂ → R_A a₁ a₂ → R_B b₂ b₁ := by
  constructor
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ hR
    by_cases hEq : a₂ = a₁
    · subst hEq; cases Part.mem_unique hb₁ hb₂; exact hB b₁
    · rcases (mem_weakPred R_B).mp (h hb₁ hb₂ ⟨hR, hEq⟩) with hRB | rfl
      · exact hRB
      · exact hB b₂
  · intro h a₁ a₂ b₁ b₂ hb₁ hb₂ ⟨hR, _⟩
    exact (mem_weakPred R_B).mpr (Or.inl (h hb₁ hb₂ hR))

end FunctionalProperties

/-! ### Section 2.2: Syntax of the Language $L_{T\times W}$ -/

/-- Formulas of the basic modal-temporal language $L_{T\times W}$ over a type `V` of propositional
variables, generated by $A ::= \bot \mid p \mid (A \to A) \mid \square A \mid G A \mid H A$. -/
inductive Formula (V : Type*) : Type _
  | bot : Formula V
  | var : V → Formula V
  | imp : Formula V → Formula V → Formula V
  | box : Formula V → Formula V
  | G : Formula V → Formula V
  | H : Formula V → Formula V
  deriving DecidableEq, Repr

namespace Formula

variable {V : Type*}

/-- Derived truth constant $\top := \bot \to \bot$. -/
def top : Formula V := .imp .bot .bot

/-- Derived negation $\neg A := A \to \bot$. -/
def neg (A : Formula V) : Formula V := .imp A .bot

/-- Derived disjunction $A \lor B := \neg A \to B$. -/
def or (A B : Formula V) : Formula V := .imp A.neg B

/-- Derived conjunction $A \land B := \neg (A \to \neg B)$. -/
def and (A B : Formula V) : Formula V := (Formula.imp A B.neg).neg

/-- Derived biconditional $A \leftrightarrow B := (A \to B) \land (B \to A)$. -/
def iff (A B : Formula V) : Formula V := (Formula.imp A B).and (Formula.imp B A)

/-- Derived existential functional modality $\lozenge A := \neg \square \neg A$. -/
def dia (A : Formula V) : Formula V := (Formula.box A.neg).neg

/-- Derived future existential modality $F A := \neg G \neg A$. -/
def F (A : Formula V) : Formula V := (Formula.G A.neg).neg

/-- Derived past existential modality $P A := \neg H \neg A$. -/
def P (A : Formula V) : Formula V := (Formula.H A.neg).neg

/-! #### Defining Formula Schemas Studied in the Paper -/

/-- Formula $(\mathit{Tot}) : \square(Hp \land p \land Gp) \to (H\square p \land G\square p)$. -/
def formTot (p : V) : Formula V :=
  .imp (.box ((Formula.H (.var p)).and ((Formula.var p).and (.G (.var p)))))
    ((Formula.H (.box (.var p))).and (.G (.box (.var p))))

/-- Simplified totality formula $(\mathit{Tot})^\circ :
\square(Hp \land Gp) \to (H\square p \land G\square p)$ for $\mathsf{LO}$. -/
def formTotCirc (p : V) : Formula V :=
  .imp (.box ((Formula.H (.var p)).and (.G (.var p))))
    ((Formula.H (.box (.var p))).and (.G (.box (.var p))))

/-- Formula $(\mathit{Surj}) : (H\square p \land G\square p) \to \square(Hp \land Gp)$. -/
def formSurj (p : V) : Formula V :=
  .imp ((Formula.H (.box (.var p))).and (.G (.box (.var p))))
    (.box ((Formula.H (.var p)).and (.G (.var p))))

/-- Formula $(\mathit{Non\text{-}Tot})^2 : P\square\bot \lor \square\bot \lor F\square\bot$. -/
def formNtot2 : Formula V :=
  (Formula.P (.box .bot)).or ((Formula.box .bot).or (Formula.F (.box .bot)))

/-- Simplified non-totality formula
$(\mathit{Non\text{-}Tot})^2_\circ : P\square\bot \lor F\square\bot$ for $\mathsf{LO}^2$ under the
standard interpretation. -/
def formNtot2Circ : Formula V :=
  (Formula.P (.box .bot)).or (Formula.F (.box .bot))

/-- Formula $(\mathit{Con})^2 : \lozenge p \to (H\square p \land G\square p)$. -/
def formCon2 (p : V) : Formula V :=
  .imp (.dia (.var p)) ((Formula.H (.box (.var p))).and (.G (.box (.var p))))

/-- Formula $(\mathit{Inj})^2 : \lozenge(Hp \land Gp) \to (H\square p \land G\square p)$. -/
def formInj2 (p : V) : Formula V :=
  .imp (.dia ((Formula.H (.var p)).and (.G (.var p))))
    ((Formula.H (.box (.var p))).and (.G (.box (.var p))))

/-- Formula $(\mathit{Inc})^2 : \lozenge Gp \to G\square p$. -/
def formInc2 (p : V) : Formula V :=
  .imp (.dia (.G (.var p))) (.G (.box (.var p)))

/-- Formula $(\mathit{Inc})^2_s : \lozenge(p \land Gp) \to G\square p$. -/
def formInc2Strict (p : V) : Formula V :=
  .imp (.dia ((Formula.var p).and (.G (.var p)))) (.G (.box (.var p)))

/-- Formula $(\mathit{Dec})^2 : \lozenge Gp \to H\square p$. -/
def formDec2 (p : V) : Formula V :=
  .imp (.dia (.G (.var p))) (.H (.box (.var p)))

/-- Formula $(\mathit{Dec})^2_s : \lozenge(p \land Gp) \to H\square p$. -/
def formDec2Strict (p : V) : Formula V :=
  .imp (.dia ((Formula.var p).and (.G (.var p)))) (.H (.box (.var p)))

/-- U-Dom formula $(UD\text{-}Inj) :
\square(Hp \land Gp) \to (\square\bot \lor (H\square p \land G\square p))$. -/
def formUDInj (p : V) : Formula V :=
  .imp (.box ((Formula.H (.var p)).and (.G (.var p))))
    ((Formula.box .bot).or ((Formula.H (.box (.var p))).and (.G (.box (.var p)))))

/-- U-Dom formula $(UD\text{-}Inc) : \square Gp \to (\square\bot \lor G\square p)$. -/
def formUDInc (p : V) : Formula V :=
  .imp (.box (.G (.var p))) ((Formula.box .bot).or (.G (.box (.var p))))

/-- U-Dom formula $(UD\text{-}StrInc) :
\square(p \land Gp) \to (\square\bot \lor G\square p)$. -/
def formUDStrInc (p : V) : Formula V :=
  .imp (.box ((Formula.var p).and (.G (.var p))))
    ((Formula.box .bot).or (.G (.box (.var p))))

/-- U-Dom formula $(UD\text{-}Dec) : \square Gp \to (\square\bot \lor H\square p)$. -/
def formUDDec (p : V) : Formula V :=
  .imp (.box (.G (.var p))) ((Formula.box .bot).or (.H (.box (.var p))))

/-- U-Dom formula $(UD\text{-}StrDec) :
\square(p \land Gp) \to (\square\bot \lor H\square p)$. -/
def formUDStrDec (p : V) : Formula V :=
  .imp (.box ((Formula.var p).and (.G (.var p))))
    ((Formula.box .bot).or (.H (.box (.var p))))

/-- U-Dom formula $(UD\text{-}Con) :
\square p \to (\square\bot \lor (H\square p \land G\square p))$. -/
def formUDCon (p : V) : Formula V :=
  .imp (.box (.var p))
    ((Formula.box .bot).or ((Formula.H (.box (.var p))).and (.G (.box (.var p)))))

end Formula

/-! ### Section 2.3: General Functional Frames, Coordinates, and Aggregate Images -/

universe u

/-- A *general functional frame* $\Sigma = (W, \mathcal{T}, \mathcal{F})$ for $L_{T\times W}$
consists of:
1. a nonempty set $W$ of flow labels (`W` with `nonempty_W`),
2. a family $\mathcal{T} = \{(T_w, R_w) \mid w \in W\}$ of nonempty sets $T_w$ (`T w` with
   `nonempty_T w`) equipped with binary relations $R_w$ (`R w`), whose fibers in the disjoint union
   $\biguplus_{w \in W} T_w$ are pairwise disjoint, and
3. a family $\mathcal{F}$ of partial accessibility functions $f_{ww'} : T_w \rightharpoonup T_{w'}$
   with at most one function per ordered pair $(w, w')$ (`func w w'`) and nonempty domain whenever
   present (`hasFunc w w' := (func w w').Dom.Nonempty`). -/
structure FunctionalFrame (W : Type u) : Type (u + 1) where
  /-- Nonemptiness of the label set $W$. -/
  nonempty_W : Nonempty W
  /-- Carrier type $T_w$ of each flow $w \in W$. -/
  T : W → Type u
  /-- Each flow $T_w$ is nonempty. -/
  nonempty_T : ∀ w : W, Nonempty (T w)
  /-- Binary temporal relation $R_w$ on each flow $T_w$. -/
  R : ∀ w : W, T w → T w → Prop
  /-- Partial accessibility function $f_{ww'} : T_w \rightharpoonup T_{w'}$ for each pair
  $(w, w')$ (with empty domain when no accessibility function from $w$ to $w'$ belongs to
  $\mathcal{F}$). -/
  func : ∀ w w' : W, T w →. T w'

namespace FunctionalFrame

variable {W : Type u} (F : FunctionalFrame W)

/-- Predicate indicating that $f_{ww'} \in \mathcal{F}$ is present in $\Sigma$ (i.e. has nonempty
domain). -/
def hasFunc (w w' : W) : Prop := (F.func w w').Dom.Nonempty

/-- The combined domain
$\mathrm{Dom}(\mathcal{F}_w) := \bigcup_{f \in \mathcal{F}_w} \mathrm{Dom}(f)$. -/
def fwDom (w : W) : Set (F.T w) := ⋃ w' : W, (F.func w w').Dom

/-- The set of *coordinates* $\mathrm{Coord}_\Sigma := \biguplus_{w \in W} T_w$ of a functional
frame $\Sigma$, represented as the dependent disjoint union `Σ w : W, F.T w`. -/
abbrev Coord : Type u := Σ w : W, F.T w

instance instNonemptyCoord : Nonempty F.Coord := by
  obtain ⟨w⟩ := F.nonempty_W
  obtain ⟨t⟩ := F.nonempty_T w
  exact ⟨⟨w, t⟩⟩

/-- Fiber injection $t \mapsto t_w = (w, t)$ embedding $T_w$ into $\mathrm{Coord}_\Sigma$. -/
def toCoord (w : W) (t : F.T w) : F.Coord := ⟨w, t⟩

/-- The coordinate fibers $T_w$ and $T_{w'}$ in $\mathrm{Coord}_\Sigma$ are disjoint whenever
$w \neq w'$. -/
theorem disjoint_coord_fibers {w w' : W} (hne : w ≠ w') :
    Disjoint (range (F.toCoord w)) (range (F.toCoord w')) := by
  rw [disjoint_iff_inter_eq_empty]
  ext ⟨v, t⟩
  simp only [mem_inter_iff, mem_range, toCoord, Sigma.mk.inj_iff, mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨t₁, rfl, _⟩ ⟨t₂, hEq, _⟩
  exact hne hEq.symm

/-- The embedded image of $X \subseteq T_w$ under the single partial function $f_{ww'}$ inside
$\mathrm{Coord}_\Sigma$. -/
def singleFuncImage (w w' : W) (X : Set (F.T w)) : Set F.Coord :=
  F.toCoord w' '' (F.func w w').image X

/-- For distinct target flows $w'_1 \neq w'_2$, the images $f_{ww'_1}(X)$ and $f_{ww'_2}(X)$ in
$\mathrm{Coord}_\Sigma$ are disjoint. -/
theorem disjoint_singleFuncImage {w w'₁ w'₂ : W} (hne : w'₁ ≠ w'₂) (X : Set (F.T w)) :
    Disjoint (F.singleFuncImage w w'₁ X) (F.singleFuncImage w w'₂ X) :=
  Disjoint.mono (image_subset_range _ _) (image_subset_range _ _) (F.disjoint_coord_fibers hne)

/-- The *aggregate image* $\mathcal{F}_w(X) := \bigcup_{f_{ww'} \in \mathcal{F}_w} f_{ww'}(X)$
inside $\mathrm{Coord}_\Sigma$. -/
def fwImage (w : W) (X : Set (F.T w)) : Set F.Coord :=
  {c : F.Coord | ∃ t ∈ X, c.2 ∈ F.func w c.1 t}

@[simp]
lemma mem_fwImage {w : W} {X : Set (F.T w)} {c : F.Coord} :
    c ∈ F.fwImage w X ↔ ∃ t ∈ X, c.2 ∈ F.func w c.1 t := Iff.rfl

lemma mem_fwImage_singleton {w : W} {t : F.T w} {c : F.Coord} :
    c ∈ F.fwImage w {t} ↔ c.2 ∈ F.func w c.1 t := by simp [fwImage]

lemma toCoord_mem_fwImage {w w' : W} {X : Set (F.T w)} {u : F.T w'} :
    (⟨w', u⟩ : F.Coord) ∈ F.fwImage w X ↔ u ∈ (F.func w w').image X := Iff.rfl

/-- $\mathcal{F}_w(X) = \bigcup_{w' \in W} f_{ww'}(X)$ as a disjoint union over target flows. -/
theorem fwImage_eq_iUnion_singleFuncImage (w : W) (X : Set (F.T w)) :
    F.fwImage w X = ⋃ w' : W, F.singleFuncImage w w' X := by
  ext ⟨w', u⟩
  simp only [mem_fwImage, mem_iUnion, singleFuncImage, mem_image, toCoord, PFun.mem_image]
  constructor
  · rintro ⟨t, ht, hu⟩; exact ⟨w', u, ⟨t, ht, hu⟩, rfl⟩
  · rintro ⟨v, s, ⟨t, ht, hs⟩, hEq⟩; cases hEq; exact ⟨t, ht, hs⟩

@[simp]
lemma fwImage_empty (w : W) : F.fwImage w ∅ = ∅ := by ext c; simp

lemma fwImage_union (w : W) (X Y : Set (F.T w)) :
    F.fwImage w (X ∪ Y) = F.fwImage w X ∪ F.fwImage w Y := by
  ext c; simp only [mem_fwImage, mem_union]; grind

@[simp]
lemma mem_fwDom {w : W} {t : F.T w} :
    t ∈ F.fwDom w ↔ ∃ w' : W, t ∈ (F.func w w').Dom := by simp [fwDom]

lemma fwImage_singleton_nonempty_iff_mem_fwDom {w : W} {t : F.T w} :
    (F.fwImage w {t}).Nonempty ↔ t ∈ F.fwDom w := by
  simp only [Set.Nonempty, mem_fwImage_singleton, mem_fwDom, PFun.mem_dom, Sigma.exists]

lemma fwImage_singleton_eq_empty_iff_notMem_fwDom {w : W} {t : F.T w} :
    F.fwImage w {t} = ∅ ↔ t ∉ F.fwDom w := by
  rw [← not_nonempty_iff_eq_empty, fwImage_singleton_nonempty_iff_mem_fwDom]

/-- The induced coordinate relation $\biguplus_{w \in W} R_w$ on $\mathrm{Coord}_\Sigma$. -/
def coordRel (c₁ c₂ : F.Coord) : Prop :=
  ∃ h : c₁.1 = c₂.1, F.R c₁.1 c₁.2 (h ▸ c₂.2)

@[simp]
lemma coordRel_mk_same {w : W} {t₁ t₂ : F.T w} :
    F.coordRel ⟨w, t₁⟩ ⟨w, t₂⟩ ↔ F.R w t₁ t₂ := by simp [coordRel]

lemma coordRel_fst_eq {c₁ c₂ : F.Coord} (h : F.coordRel c₁ c₂) : c₁.1 = c₂.1 := h.1

lemma toCoord_mem_setStrictSucc_fwImage {w w' : W} {X : Set (F.T w)} {u : F.T w'} :
    (⟨w', u⟩ : F.Coord) ∈ setStrictSucc F.coordRel (F.fwImage w X) ↔
      u ∈ setStrictSucc (F.R w') ((F.func w w').image X) := by
  simp only [mem_setStrictSucc, mem_strictSucc, Sigma.exists, coordRel, toCoord_mem_fwImage]
  constructor
  · rintro ⟨v, s, hs, ⟨hEq, hR⟩, hne⟩
    cases hEq
    exact ⟨s, hs, hR, fun hEq' ↦ hne (congrArg (Sigma.mk w') hEq')⟩
  · rintro ⟨s, hs, hR, hne⟩
    exact ⟨w', s, hs, ⟨rfl, hR⟩, fun hEq ↦ hne (Sigma.mk.inj_iff.mp hEq |>.2 |> eq_of_heq)⟩

lemma toCoord_mem_setStrictPred_fwImage {w w' : W} {X : Set (F.T w)} {u : F.T w'} :
    (⟨w', u⟩ : F.Coord) ∈ setStrictPred F.coordRel (F.fwImage w X) ↔
      u ∈ setStrictPred (F.R w') ((F.func w w').image X) := by
  simp only [mem_setStrictPred, mem_strictPred, Sigma.exists, coordRel, toCoord_mem_fwImage]
  constructor
  · rintro ⟨v, s, hs, ⟨hEq, hR⟩, hne⟩
    cases hEq
    exact ⟨s, hs, hR, fun hEq' ↦ hne (congrArg (Sigma.mk w') hEq')⟩
  · rintro ⟨s, hs, hR, hne⟩
    exact ⟨w', s, hs, ⟨rfl, hR⟩, fun hEq ↦ hne (Sigma.mk.inj_iff.mp hEq |>.2 |> eq_of_heq)⟩

lemma toCoord_mem_setWeakSucc_fwImage {w w' : W} {X : Set (F.T w)} {u : F.T w'} :
    (⟨w', u⟩ : F.Coord) ∈ setWeakSucc F.coordRel (F.fwImage w X) ↔
      u ∈ setWeakSucc (F.R w') ((F.func w w').image X) := by
  simp only [mem_setWeakSucc, mem_weakSucc, Sigma.exists, coordRel, toCoord_mem_fwImage]
  constructor
  · rintro ⟨v, s, hs, ⟨hEq, hR⟩ | hEq⟩
    · cases hEq; exact ⟨s, hs, Or.inl hR⟩
    · cases hEq; exact ⟨u, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, hR | hEq⟩
    · exact ⟨w', s, hs, Or.inl ⟨rfl, hR⟩⟩
    · subst hEq; exact ⟨w', u, hs, Or.inr rfl⟩

lemma toCoord_mem_setWeakPred_fwImage {w w' : W} {X : Set (F.T w)} {u : F.T w'} :
    (⟨w', u⟩ : F.Coord) ∈ setWeakPred F.coordRel (F.fwImage w X) ↔
      u ∈ setWeakPred (F.R w') ((F.func w w').image X) := by
  simp only [mem_setWeakPred, mem_weakPred, Sigma.exists, coordRel, toCoord_mem_fwImage]
  constructor
  · rintro ⟨v, s, hs, ⟨hEq, hR⟩ | hEq⟩
    · cases hEq; exact ⟨s, hs, Or.inl hR⟩
    · cases hEq; exact ⟨u, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, hR | hEq⟩
    · exact ⟨w', s, hs, Or.inl ⟨rfl, hR⟩⟩
    · subst hEq; exact ⟨w', u, hs, Or.inr rfl⟩

/-- A functional frame $\Sigma$ belongs to order class $\mathbb{K}^{\mathsf{O}}$ if every flow
relation $R_w$ satisfies $\mathsf{O}$. -/
def IsOfOrderType (O : OrderType) : Prop :=
  ∀ w : W, O.Satisfies (F.R w)

/-- A functional frame $\Sigma$ satisfies functional property $P$ ($\Sigma \in \mathbb{K}_P$) if
every accessibility function $f_{ww'} \in \mathcal{F}$ satisfies $P$. -/
def SatisfiesFuncProp (P : FuncProp) : Prop :=
  ∀ w w' : W, F.hasFunc w w' → P.Holds (F.R w) (F.R w') (F.func w w')

/-- Reflexive closure of a functional frame $\Sigma$ (Convention RC), obtained by taking the
reflexive closure of each flow relation $R_w$ while preserving all flows and functions. -/
def reflClosure : FunctionalFrame W where
  nonempty_W := F.nonempty_W
  T := F.T
  nonempty_T := F.nonempty_T
  R w := reflClosureRel (F.R w)
  func := F.func

lemma reflClosure_isOfOrderType_PRE (h : F.IsOfOrderType .sPRE) :
    F.reflClosure.IsOfOrderType .PRE :=
  fun w ↦ (h w).isPreorderRel_reflClosureRel

lemma reflClosure_isOfOrderType_PO (h : F.IsOfOrderType .sPRE) :
    F.reflClosure.IsOfOrderType .PO :=
  fun w ↦ (h w).isPartialOrderRel_reflClosureRel

lemma reflClosure_isOfOrderType_LO (h : F.IsOfOrderType .sLO) :
    F.reflClosure.IsOfOrderType .LO :=
  fun w ↦ (h w).isLinearOrderRel_reflClosureRel

@[simp]
lemma reflClosure_satisfiesFuncProp_iff (P : FuncProp) :
    F.reflClosure.SatisfiesFuncProp P ↔ F.SatisfiesFuncProp P := by
  refine forall₂_congr fun w w' ↦ imp_congr_right fun _ ↦ ?_
  cases P <;>
    simp only [FuncProp.Holds, reflClosure, IsIncreasingPFun, IsDecreasingPFun,
      IsStrictlyIncreasingPFun, IsStrictlyDecreasingPFun, strictSucc_reflClosureRel,
      weakSucc_reflClosureRel, weakPred_reflClosureRel, strictPred_reflClosureRel] <;>
    rfl

lemma reflClosure_coordRel_eq :
    F.reflClosure.coordRel = reflClosureRel F.coordRel := by
  funext ⟨w₁, t₁⟩ ⟨w₂, t₂⟩
  apply propext
  simp only [coordRel, reflClosure, reflClosureRel_iff]
  constructor
  · rintro ⟨hEq, hR⟩
    cases hEq
    rcases hR with hR | hEq'
    · exact Or.inl ⟨rfl, hR⟩
    · exact Or.inr (congrArg (Sigma.mk w₁) hEq')
  · rintro (⟨hEq, hR⟩ | hEq)
    · cases hEq; exact ⟨rfl, Or.inl hR⟩
    · cases hEq; exact ⟨rfl, Or.inr rfl⟩

end FunctionalFrame

/-! ### Section 2.4: Functional Models, Standard vs. Strict Temporal Semantics, and Validity -/

/-- Choice of semantic reading for the temporal operators $G$ and $H$:
- `standard`: evaluates $G, H$ over $R_w(t_w)$ and $R_w^{-1}(t_w)$ (including the current instant
  when a reflexive loop is present);
- `strict`: evaluates $G^\ast, H^\ast$ over the irreflexive core $R_w^\bullet(t_w)$ and
  $(R_w^\bullet)^{-1}(t_w)$ (always excluding the current instant). -/
inductive TemporalSem : Type
  | standard
  | strict
  deriving DecidableEq, Repr

/-- A *general functional model* $\mathcal{M} = (\Sigma, h)$ over a functional frame $\Sigma$
assigns to each propositional variable $p \in \mathcal{V}$ a subset
$h(p) \subseteq \mathrm{Coord}_\Sigma$. -/
structure FunctionalModel {W : Type u} (F : FunctionalFrame W) (V : Type*) where
  /-- Propositional valuation assigning a truth set in $\mathrm{Coord}_\Sigma$ to each atom. -/
  val : V → Set F.Coord

namespace Formula

variable {W : Type u} {V : Type*} {F : FunctionalFrame W}

/-- The functional interpretation (truth set) $h(A) \subseteq \mathrm{Coord}_\Sigma$ of a formula
$A \in L_{T\times W}$ in a functional model $\mathcal{M} = (\Sigma, h)$ under temporal reading
`sem` (`standard` for $G, H$ or `strict` for $G^\ast, H^\ast$). -/
def truthSet (sem : TemporalSem) (M : FunctionalModel F V) : Formula V → Set F.Coord
  | .bot => ∅
  | .var p => M.val p
  | .imp A B => (truthSet sem M A)ᶜ ∪ truthSet sem M B
  | .box A => {c : F.Coord | F.fwImage c.1 {c.2} ⊆ truthSet sem M A}
  | .G A =>
      match sem with
      | .standard => {c : F.Coord | relImage F.coordRel c ⊆ truthSet sem M A}
      | .strict => {c : F.Coord | strictSucc F.coordRel c ⊆ truthSet sem M A}
  | .H A =>
      match sem with
      | .standard => {c : F.Coord | relPreimage F.coordRel c ⊆ truthSet sem M A}
      | .strict => {c : F.Coord | strictPred F.coordRel c ⊆ truthSet sem M A}

/-- Formula $A$ is *true at* coordinate $c \in \mathrm{Coord}_\Sigma$ in $\mathcal{M}$
($\mathcal{M}, c \models A$) if $c \in h(A)$. -/
def Satisfies (sem : TemporalSem) (M : FunctionalModel F V) (c : F.Coord) (A : Formula V) :
    Prop :=
  c ∈ A.truthSet sem M

/-- Formula $A$ is *valid in a model* $\mathcal{M} = (\Sigma, h)$ if
$h(A) = \mathrm{Coord}_\Sigma$. -/
def ValidInModel (sem : TemporalSem) (M : FunctionalModel F V) (A : Formula V) : Prop :=
  A.truthSet sem M = univ

/-- Formula $A$ is *valid in a functional frame* $\Sigma$ if it is valid in every model on
$\Sigma$. -/
def ValidInFrame (sem : TemporalSem) (F : FunctionalFrame W) (A : Formula V) : Prop :=
  ∀ M : FunctionalModel F V, A.ValidInModel sem M

/-- Formula $A$ is *valid* if it is valid in every functional frame
$\Sigma = (W, \mathcal{T}, \mathcal{F})$. -/
def Valid (sem : TemporalSem) (A : Formula V) : Prop :=
  ∀ {W : Type u} (F : FunctionalFrame.{u} W), A.ValidInFrame sem F

@[simp]
lemma satisfies_iff {sem : TemporalSem} {M : FunctionalModel F V} {c : F.Coord}
    {A : Formula V} :
    A.Satisfies sem M c ↔ c ∈ A.truthSet sem M := Iff.rfl

@[simp]
lemma validInModel_iff_forall {sem : TemporalSem} {M : FunctionalModel F V} {A : Formula V} :
    A.ValidInModel sem M ↔ ∀ c : F.Coord, c ∈ A.truthSet sem M :=
  eq_univ_iff_forall

@[simp]
lemma truthSet_bot (sem : TemporalSem) (M : FunctionalModel F V) :
    (Formula.bot : Formula V).truthSet sem M = ∅ := rfl

@[simp]
lemma truthSet_var (sem : TemporalSem) (M : FunctionalModel F V) (p : V) :
    (Formula.var p).truthSet sem M = M.val p := rfl

@[simp]
lemma mem_truthSet_imp {sem : TemporalSem} {M : FunctionalModel F V}
    {A B : Formula V} {c : F.Coord} :
    c ∈ (Formula.imp A B).truthSet sem M ↔
      c ∈ A.truthSet sem M → c ∈ B.truthSet sem M := by
  simp only [truthSet, mem_union, mem_compl_iff]; tauto

@[simp]
lemma mem_truthSet_top {sem : TemporalSem} {M : FunctionalModel F V} {c : F.Coord} :
    c ∈ (Formula.top : Formula V).truthSet sem M := by simp [Formula.top]

@[simp]
lemma mem_truthSet_neg {sem : TemporalSem} {M : FunctionalModel F V}
    {A : Formula V} {c : F.Coord} :
    c ∈ A.neg.truthSet sem M ↔ c ∉ A.truthSet sem M := by simp [Formula.neg]

@[simp]
lemma mem_truthSet_or {sem : TemporalSem} {M : FunctionalModel F V}
    {A B : Formula V} {c : F.Coord} :
    c ∈ (A.or B).truthSet sem M ↔
      c ∈ A.truthSet sem M ∨ c ∈ B.truthSet sem M := by
  simp only [Formula.or, mem_truthSet_imp, mem_truthSet_neg]; tauto

@[simp]
lemma mem_truthSet_and {sem : TemporalSem} {M : FunctionalModel F V}
    {A B : Formula V} {c : F.Coord} :
    c ∈ (A.and B).truthSet sem M ↔
      c ∈ A.truthSet sem M ∧ c ∈ B.truthSet sem M := by
  simp only [Formula.and, mem_truthSet_neg, mem_truthSet_imp]; tauto

@[simp]
lemma mem_truthSet_iff {sem : TemporalSem} {M : FunctionalModel F V}
    {A B : Formula V} {c : F.Coord} :
    c ∈ (A.iff B).truthSet sem M ↔
      (c ∈ A.truthSet sem M ↔ c ∈ B.truthSet sem M) := by
  simp only [Formula.iff, mem_truthSet_and, mem_truthSet_imp]; tauto

@[simp]
lemma mem_truthSet_box {sem : TemporalSem} {M : FunctionalModel F V}
    {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.box.truthSet sem M ↔
      F.fwImage w {t} ⊆ A.truthSet sem M := Iff.rfl

@[simp]
lemma mem_truthSet_dia {sem : TemporalSem} {M : FunctionalModel F V}
    {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.dia.truthSet sem M ↔
      ∃ c ∈ F.fwImage w {t}, c ∈ A.truthSet sem M := by
  simp only [Formula.dia, mem_truthSet_neg, mem_truthSet_box, subset_def]
  push Not; rfl

@[simp]
lemma mem_truthSet_G_standard {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.G.truthSet .standard M ↔
      ∀ s : F.T w, F.R w t s → (⟨w, s⟩ : F.Coord) ∈ A.truthSet .standard M := by
  simp only [truthSet, subset_def, mem_relImage, Sigma.forall, FunctionalFrame.coordRel]
  constructor
  · exact fun h s hR ↦ h w s ⟨rfl, hR⟩
  · rintro h w' s ⟨hEq, hR⟩; cases hEq; exact h s hR

@[simp]
lemma mem_truthSet_H_standard {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.H.truthSet .standard M ↔
      ∀ s : F.T w, F.R w s t → (⟨w, s⟩ : F.Coord) ∈ A.truthSet .standard M := by
  simp only [truthSet, subset_def, mem_relPreimage, Sigma.forall, FunctionalFrame.coordRel]
  constructor
  · exact fun h s hR ↦ h w s ⟨rfl, hR⟩
  · rintro h w' s ⟨hEq, hR⟩; cases hEq; exact h s hR

@[simp]
lemma mem_truthSet_G_strict {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.G.truthSet .strict M ↔
      ∀ s ∈ strictSucc (F.R w) t, (⟨w, s⟩ : F.Coord) ∈ A.truthSet .strict M := by
  simp only [truthSet, subset_def, mem_strictSucc, Sigma.forall, FunctionalFrame.coordRel]
  constructor
  · intro h s hs
    exact h w s ⟨⟨rfl, hs.1⟩, fun hEq ↦ hs.2 (Sigma.mk.inj_iff.mp hEq |>.2 |> eq_of_heq)⟩
  · rintro h w' s ⟨⟨hEq, hR⟩, hne⟩
    cases hEq
    exact h s ⟨hR, fun hEq' ↦ hne (congrArg (Sigma.mk w) hEq')⟩

@[simp]
lemma mem_truthSet_H_strict {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.H.truthSet .strict M ↔
      ∀ s ∈ strictPred (F.R w) t, (⟨w, s⟩ : F.Coord) ∈ A.truthSet .strict M := by
  simp only [truthSet, subset_def, mem_strictPred, Sigma.forall, FunctionalFrame.coordRel]
  constructor
  · intro h s hs
    exact h w s ⟨⟨rfl, hs.1⟩, fun hEq ↦ hs.2 (Sigma.mk.inj_iff.mp hEq |>.2 |> eq_of_heq)⟩
  · rintro h w' s ⟨⟨hEq, hR⟩, hne⟩
    cases hEq
    exact h s ⟨hR, fun hEq' ↦ hne (congrArg (Sigma.mk w) hEq')⟩

@[simp]
lemma mem_truthSet_F_standard {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.F.truthSet .standard M ↔
      ∃ s : F.T w, F.R w t s ∧ (⟨w, s⟩ : F.Coord) ∈ A.truthSet .standard M := by
  simp only [Formula.F, mem_truthSet_neg, mem_truthSet_G_standard]; push Not; rfl

@[simp]
lemma mem_truthSet_P_standard {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.P.truthSet .standard M ↔
      ∃ s : F.T w, F.R w s t ∧ (⟨w, s⟩ : F.Coord) ∈ A.truthSet .standard M := by
  simp only [Formula.P, mem_truthSet_neg, mem_truthSet_H_standard]; push Not; rfl

@[simp]
lemma mem_truthSet_F_strict {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.F.truthSet .strict M ↔
      ∃ s ∈ strictSucc (F.R w) t, (⟨w, s⟩ : F.Coord) ∈ A.truthSet .strict M := by
  simp only [Formula.F, mem_truthSet_neg, mem_truthSet_G_strict]; push Not; rfl

@[simp]
lemma mem_truthSet_P_strict {M : FunctionalModel F V} {A : Formula V} {w : W} {t : F.T w} :
    (⟨w, t⟩ : F.Coord) ∈ A.P.truthSet .strict M ↔
      ∃ s ∈ strictPred (F.R w) t, (⟨w, s⟩ : F.Coord) ∈ A.truthSet .strict M := by
  simp only [Formula.P, mem_truthSet_neg, mem_truthSet_H_strict]; push Not; rfl

/-- In irreflexive frames ($\forall w, R_w = R_w^\bullet$), the standard and strict temporal
interpretations coincide on all formulas. -/
theorem truthSet_standard_eq_strict_of_irrefl
    (hirrefl : ∀ (w : W) (t : F.T w), ¬ F.R w t t)
    (M : FunctionalModel F V) (A : Formula V) :
    A.truthSet .standard M = A.truthSet .strict M := by
  have hCoordIrrefl : ∀ c : F.Coord, ¬ F.coordRel c c := by
    rintro ⟨w, t⟩ ⟨_, hR⟩; exact hirrefl w t hR
  induction A with
  | bot => rfl
  | var p => rfl
  | imp A B ihA ihB => simp [truthSet, ihA, ihB]
  | box A ih => simp [truthSet, ih]
  | G A ih =>
      ext c
      simp [truthSet, ih, strictSucc_eq_relImage_of_irrefl F.coordRel hCoordIrrefl c]
  | H A ih =>
      ext c
      simp [truthSet, ih, strictPred_eq_relPreimage_of_irrefl F.coordRel hCoordIrrefl c]

/-- Under the strict interpretation ($G^\ast, H^\ast$), evaluating any formula on the reflexive
closure $\Sigma^{\mathrm{RC}}$ yields the exact same truth set as evaluating it on $\Sigma$. -/
theorem truthSet_strict_reflClosure_eq
    (val : V → Set F.Coord) (A : Formula V) :
    @truthSet W V F.reflClosure .strict ⟨val⟩ A =
      @truthSet W V F .strict ⟨val⟩ A := by
  induction A with
  | bot => rfl
  | var p => rfl
  | imp A B ihA ihB => exact congrArg₂ (fun (s t : Set F.Coord) ↦ sᶜ ∪ t) ihA ihB
  | box A ih =>
      dsimp only [truthSet]
      rw [ih]
      rfl
  | G A ih =>
      dsimp only [truthSet]
      rw [FunctionalFrame.reflClosure_coordRel_eq, ih]
      exact congrArg
        (fun (f : F.Coord → Set F.Coord) ↦ {c : F.Coord | f c ⊆ @truthSet W V F .strict ⟨val⟩ A})
        (funext (strictSucc_reflClosureRel F.coordRel))
  | H A ih =>
      dsimp only [truthSet]
      rw [FunctionalFrame.reflClosure_coordRel_eq, ih]
      exact congrArg
        (fun (f : F.Coord → Set F.Coord) ↦ {c : F.Coord | f c ⊆ @truthSet W V F .strict ⟨val⟩ A})
        (funext (strictPred_reflClosureRel F.coordRel))

theorem validInFrame_strict_reflClosure_iff (A : Formula V) :
    A.ValidInFrame .strict F.reflClosure ↔ A.ValidInFrame .strict F :=
  ⟨fun h ⟨val⟩ ↦ (@truthSet_strict_reflClosure_eq W V F val A).symm.trans (h ⟨val⟩),
   fun h ⟨val⟩ ↦ (@truthSet_strict_reflClosure_eq W V F val A).trans (h ⟨val⟩)⟩

lemma validInFrame_iff {sem : TemporalSem} {A : Formula V} :
    A.ValidInFrame sem F ↔ ∀ (M : FunctionalModel F V) (c : F.Coord), c ∈ A.truthSet sem M := by
  simp [ValidInFrame]

lemma formTot_eq (p : V) :
    formTot p = .imp (.box ((Formula.H (.var p)).and ((Formula.var p).and (.G (.var p)))))
      ((Formula.H (.box (.var p))).and (.G (.box (.var p)))) := rfl

lemma formTotCirc_eq (p : V) :
    formTotCirc p = .imp (.box ((Formula.H (.var p)).and (.G (.var p))))
      ((Formula.H (.box (.var p))).and (.G (.box (.var p)))) := rfl

lemma formSurj_eq (p : V) :
    formSurj p = .imp ((Formula.H (.box (.var p))).and (.G (.box (.var p))))
      (.box ((Formula.H (.var p)).and (.G (.var p)))) := rfl

lemma formNtot2_eq :
    (formNtot2 : Formula V) =
      (Formula.P (.box .bot)).or ((Formula.box .bot).or (Formula.F (.box .bot))) := rfl

lemma formNtot2Circ_eq :
    (formNtot2Circ : Formula V) = (Formula.P (.box .bot)).or (Formula.F (.box .bot)) := rfl

lemma formCon2_eq (p : V) :
    formCon2 p = .imp (.dia (.var p)) ((Formula.H (.box (.var p))).and (.G (.box (.var p)))) := rfl

lemma formInj2_eq (p : V) :
    formInj2 p = .imp (.dia ((Formula.H (.var p)).and (.G (.var p))))
      ((Formula.H (.box (.var p))).and (.G (.box (.var p)))) := rfl

lemma formInc2_eq (p : V) :
    formInc2 p = .imp (.dia (.G (.var p))) (.G (.box (.var p))) := rfl

lemma formInc2Strict_eq (p : V) :
    formInc2Strict p = .imp (.dia ((Formula.var p).and (.G (.var p)))) (.G (.box (.var p))) := rfl

lemma formDec2_eq (p : V) :
    formDec2 p = .imp (.dia (.G (.var p))) (.H (.box (.var p))) := rfl

lemma formDec2Strict_eq (p : V) :
    formDec2Strict p = .imp (.dia ((Formula.var p).and (.G (.var p)))) (.H (.box (.var p))) := rfl

lemma formUDInj_eq (p : V) :
    formUDInj p = .imp (.box ((Formula.H (.var p)).and (.G (.var p))))
      ((Formula.box .bot).or ((Formula.H (.box (.var p))).and (.G (.box (.var p))))) := rfl

lemma formUDInc_eq (p : V) :
    formUDInc p = .imp (.box (.G (.var p))) ((Formula.box .bot).or (.G (.box (.var p)))) := rfl

lemma formUDStrInc_eq (p : V) :
    formUDStrInc p = .imp (.box ((Formula.var p).and (.G (.var p))))
      ((Formula.box .bot).or (.G (.box (.var p)))) := rfl

lemma formUDDec_eq (p : V) :
    formUDDec p = .imp (.box (.G (.var p))) ((Formula.box .bot).or (.H (.box (.var p)))) := rfl

lemma formUDStrDec_eq (p : V) :
    formUDStrDec p = .imp (.box ((Formula.var p).and (.G (.var p))))
      ((Formula.box .bot).or (.H (.box (.var p)))) := rfl

lemma formUDCon_eq (p : V) :
    formUDCon p = .imp (.box (.var p))
      ((Formula.box .bot).or ((Formula.H (.box (.var p))).and (.G (.box (.var p))))) := rfl

end Formula

/-! ### Additional API Equivalences for Order Types, Functional Properties, and Frames -/

@[simp]
lemma OrderType.satisfies_PRE {α : Type*} {R : α → α → Prop} :
    OrderType.PRE.Satisfies R ↔ IsPreorderRel R := Iff.rfl

@[simp]
lemma OrderType.satisfies_sPRE {α : Type*} {R : α → α → Prop} :
    OrderType.sPRE.Satisfies R ↔ IsStrictPreorderRel R := Iff.rfl

@[simp]
lemma OrderType.satisfies_PO {α : Type*} {R : α → α → Prop} :
    OrderType.PO.Satisfies R ↔ IsPartialOrderRel R := Iff.rfl

@[simp]
lemma OrderType.satisfies_LO {α : Type*} {R : α → α → Prop} :
    OrderType.LO.Satisfies R ↔ IsLinearOrderRel R := Iff.rfl

@[simp]
lemma OrderType.satisfies_sLO {α : Type*} {R : α → α → Prop} :
    OrderType.sLO.Satisfies R ↔ IsStrictLinearOrderRel R := Iff.rfl

@[simp]
lemma FuncProp.holds_totality {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.totality.Holds R_A R_B f ↔ IsTotalPFun f := Iff.rfl

@[simp]
lemma FuncProp.holds_nonTotality {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.nonTotality.Holds R_A R_B f ↔ IsNonTotalPFun f := Iff.rfl

@[simp]
lemma FuncProp.holds_injectivity {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.injectivity.Holds R_A R_B f ↔ IsInjectivePFun f := Iff.rfl

@[simp]
lemma FuncProp.holds_surjectivity {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.surjectivity.Holds R_A R_B f ↔ IsSurjectivePFun f := Iff.rfl

@[simp]
lemma FuncProp.holds_monotonicity {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.monotonicity.Holds R_A R_B f ↔ IsIncreasingPFun R_A R_B f := Iff.rfl

@[simp]
lemma FuncProp.holds_strictMonotonicity {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.strictMonotonicity.Holds R_A R_B f ↔ IsStrictlyIncreasingPFun R_A R_B f := Iff.rfl

@[simp]
lemma FuncProp.holds_antitonicity {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.antitonicity.Holds R_A R_B f ↔ IsDecreasingPFun R_A R_B f := Iff.rfl

@[simp]
lemma FuncProp.holds_strictAntitonicity {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.strictAntitonicity.Holds R_A R_B f ↔ IsStrictlyDecreasingPFun R_A R_B f := Iff.rfl

@[simp]
lemma FuncProp.holds_constancy {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    FuncProp.constancy.Holds R_A R_B f ↔ IsConstantPFun f := Iff.rfl

lemma isInjectivePFun_iff {A B : Type*} {f : A →. B} :
    IsInjectivePFun f ↔ ∀ ⦃a₁ a₂ : A⦄ ⦃b : B⦄, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂ := Iff.rfl

lemma isIncreasingPFun_iff {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop} {f : A →. B} :
    IsIncreasingPFun R_A R_B f ↔
      ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
        b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ weakSucc R_B b₁ := Iff.rfl

lemma isDecreasingPFun_iff {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop} {f : A →. B} :
    IsDecreasingPFun R_A R_B f ↔
      ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
        b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ weakPred R_B b₁ := Iff.rfl

lemma isStrictlyIncreasingPFun_iff {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    IsStrictlyIncreasingPFun R_A R_B f ↔
      ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
        b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ strictSucc R_B b₁ := Iff.rfl

lemma isStrictlyDecreasingPFun_iff {A B : Type*} {R_A : A → A → Prop} {R_B : B → B → Prop}
    {f : A →. B} :
    IsStrictlyDecreasingPFun R_A R_B f ↔
      ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
        b₁ ∈ f a₁ → b₂ ∈ f a₂ → a₂ ∈ strictSucc R_A a₁ → b₂ ∈ strictPred R_B b₁ := Iff.rfl

lemma isConstantPFun_iff {A B : Type*} {f : A →. B} :
    IsConstantPFun f ↔ ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, b₁ ∈ f a₁ → b₂ ∈ f a₂ → b₁ = b₂ := Iff.rfl

lemma FunctionalFrame.hasFunc_iff {W : Type u} {F : FunctionalFrame W} {w w' : W} :
    F.hasFunc w w' ↔ (F.func w w').Dom.Nonempty := Iff.rfl

lemma FunctionalFrame.isOfOrderType_iff {W : Type u} {F : FunctionalFrame W} {O : OrderType} :
    F.IsOfOrderType O ↔ ∀ w : W, O.Satisfies (F.R w) := Iff.rfl

lemma Formula.top_def {V : Type*} : (Formula.top : Formula V) = .imp .bot .bot := rfl
lemma Formula.neg_def {V : Type*} (A : Formula V) : A.neg = .imp A .bot := rfl
lemma Formula.or_def {V : Type*} (A B : Formula V) : A.or B = .imp A.neg B := rfl
lemma Formula.and_def {V : Type*} (A B : Formula V) : A.and B = (Formula.imp A B.neg).neg := rfl
lemma Formula.iff_def {V : Type*} (A B : Formula V) :
    A.iff B = (Formula.imp A B).and (Formula.imp B A) := rfl
lemma Formula.dia_def {V : Type*} (A : Formula V) : A.dia = (Formula.box A.neg).neg := rfl
lemma Formula.F_def {V : Type*} (A : Formula V) : A.F = (Formula.G A.neg).neg := rfl
lemma Formula.P_def {V : Type*} (A : Formula V) : A.P = (Formula.H A.neg).neg := rfl

lemma isPreorderRel_iff {α : Type*} {R : α → α → Prop} :
    IsPreorderRel R ↔ (∀ x, R x x) ∧ ∀ x y z, R x y → R y z → R x z := Iff.rfl

lemma isStrictPreorderRel_iff {α : Type*} {R : α → α → Prop} :
    IsStrictPreorderRel R ↔ (∀ x, ¬ R x x) ∧ ∀ x y z, R x y → R y z → R x z := Iff.rfl

lemma isPartialOrderRel_iff {α : Type*} {R : α → α → Prop} :
    IsPartialOrderRel R ↔ IsPreorderRel R ∧ ∀ x y, R x y → R y x → x = y := Iff.rfl

lemma isLinearOrderRel_iff {α : Type*} {R : α → α → Prop} :
    IsLinearOrderRel R ↔ IsPartialOrderRel R ∧ ∀ x y, R x y ∨ R y x := Iff.rfl

lemma isStrictLinearOrderRel_iff {α : Type*} {R : α → α → Prop} :
    IsStrictLinearOrderRel R ↔ IsStrictPreorderRel R ∧ ∀ x y, R x y ∨ x = y ∨ R y x := Iff.rfl

lemma isLinearConnectedRel_iff {α : Type*} {R : α → α → Prop} :
    IsLinearConnectedRel R ↔ ∀ x y, x ≠ y → R x y ∨ R y x := Iff.rfl

@[simp]
lemma FunctionalFrame.toCoord_apply {W : Type u} (F : FunctionalFrame W) (w : W) (t : F.T w) :
    F.toCoord w t = ⟨w, t⟩ := rfl

lemma FunctionalFrame.singleFuncImage_def {W : Type u} (F : FunctionalFrame W)
    (w w' : W) (X : Set (F.T w)) :
    F.singleFuncImage w w' X = F.toCoord w' '' (F.func w w').image X := rfl

@[simp]
lemma FunctionalFrame.toCoord_mem_singleFuncImage {W : Type u} (F : FunctionalFrame W)
    {w w' : W} {X : Set (F.T w)} {u : F.T w'} :
    (⟨w', u⟩ : F.Coord) ∈ F.singleFuncImage w w' X ↔ u ∈ (F.func w w').image X := by
  simp only [singleFuncImage, mem_image, toCoord, Sigma.mk.inj_iff, true_and, heq_eq_eq,
    exists_eq_right]

lemma FunctionalFrame.coordRel_iff {W : Type u} (F : FunctionalFrame W) (c₁ c₂ : F.Coord) :
    F.coordRel c₁ c₂ ↔ ∃ h : c₁.1 = c₂.1, F.R c₁.1 c₁.2 (h ▸ c₂.2) := Iff.rfl

@[simp]
lemma FunctionalFrame.reflClosure_T {W : Type u} (F : FunctionalFrame W) (w : W) :
    F.reflClosure.T w = F.T w := rfl

@[simp]
lemma FunctionalFrame.reflClosure_R_iff {W : Type u} (F : FunctionalFrame W) (w : W)
    (t₁ t₂ : F.T w) :
    F.reflClosure.R w t₁ t₂ ↔ reflClosureRel (F.R w) t₁ t₂ := Iff.rfl

@[simp]
lemma FunctionalFrame.reflClosure_func {W : Type u} (F : FunctionalFrame W) (w w' : W) :
    F.reflClosure.func w w' = F.func w w' := rfl

@[simp]
lemma FunctionalFrame.reflClosure_fwImage {W : Type u} (F : FunctionalFrame W) (w : W)
    (X : Set (F.T w)) :
    F.reflClosure.fwImage w X = F.fwImage w X := rfl

lemma FunctionalFrame.satisfiesFuncProp_iff {W : Type u} {F : FunctionalFrame W} {P : FuncProp} :
    F.SatisfiesFuncProp P ↔
      ∀ w w' : W, F.hasFunc w w' → P.Holds (F.R w) (F.R w') (F.func w w') := Iff.rfl

end Papers.arxiv_2607_01110
