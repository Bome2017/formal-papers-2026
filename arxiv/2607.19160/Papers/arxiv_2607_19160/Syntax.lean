module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Tay, Harsh Beohar, Charles Grellois,
   "A coalgebraic higher-order modal fixed-point logic", arXiv:2607.19160,
   https://arxiv.org/abs/2607.19160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Tauto

/-!
# Syntax, Typing, and Order of Coalgebraic HFL

This module formalizes the syntax, $\alpha$-equivalence, type system, unique-types property,
and formula order of the coalgebraic higher-order modal fixed-point logic
$\mathsf{HFL}_{\mathrm{Mod}}^{\mathbb{B}}$ from Section 2 of Tay, Beohar, and Grellois,
*A coalgebraic higher-order modal fixed-point logic* (`arXiv:2607.19160`, `main.tex:170-320`).

## Main definitions

- `Ty`, `Ty.order`, `Ty.arrowMany`: simple types generated from base type `•`, their order, and
  right-associative iterated arrow types (`main.tex:174-191`).
- `Ctx`: finite-domain partial functions `Var ⇀ Ty` (`main.tex:215`).
- `RawFormula`, `CanonFormula`, `AlphaEquiv`, `Formula`: raw HFL formulas, canonical locally
  nameless / de Bruijn representations, $\alpha$-equivalence, and the $\alpha$-quotient `Formula`
  (`defn_syntax`, `main.tex:195-205`).
## Main results

- `Ty.order_arrowMany_base`:
  $\mathrm{ord}(\tau_1 \to \cdots \to \tau_n \to \bullet) = 1 + \max_i \mathrm{ord}(\tau_i)$
  (`main.tex:188-190`).
- `RawFormula.toCanon_singleton`, `exists_rawFormula_toCanon`, `Formula.ext`: exact bijection
  between $\alpha$-equivalence classes of raw formulas and locally closed canonical formulas.
-/

public section

namespace Papers.arxiv_2607_19160

universe u v

/-! ### Simple Types and Type Order (`main.tex:174-191`) -/

/-- Simple types of coalgebraic HFL, generated from the base type `•` (`base`) and right-associative
function arrows (`arrow`). -/
inductive Ty : Type
  /-- The base type `•`. -/
  | base : Ty
  /-- Function type `τ₁ → τ₂`. -/
  | arrow : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- The order `ord(τ)` of a simple type (`main.tex:183-186`). -/
def Ty.order : Ty → ℕ
  | .base => 0
  | .arrow τ₁ τ₂ => max (τ₁.order + 1) τ₂.order

@[simp]
theorem Ty.order_base : Ty.base.order = 0 := by rfl

@[simp]
theorem Ty.order_arrow (τ₁ τ₂ : Ty) :
    (Ty.arrow τ₁ τ₂).order = max (τ₁.order + 1) τ₂.order := by rfl

/-- Right-associative iterated arrow type `τ₁ → τ₂ → ⋯ → τₙ → τ` (`main.tex:180`). -/
def Ty.arrowMany : List Ty → Ty → Ty
  | [], τ => τ
  | τ₁ :: ts, τ => .arrow τ₁ (Ty.arrowMany ts τ)

@[simp]
theorem Ty.arrowMany_nil (τ : Ty) : Ty.arrowMany [] τ = τ := by rfl

@[simp]
theorem Ty.arrowMany_cons (τ₁ : Ty) (ts : List Ty) (τ : Ty) :
    Ty.arrowMany (τ₁ :: ts) τ = .arrow τ₁ (Ty.arrowMany ts τ) := by rfl

/-- Order formula for right-associative arrow types ending in `•` (`main.tex:188-190`):
for any non-empty list `[τ₁, ..., τₙ]`,
`ord(τ₁ → ⋯ → τₙ → •) = 1 + max(ord(τ₁), ..., ord(τₙ))`. -/
theorem Ty.order_arrowMany_base (ts : List Ty) (hts : ts ≠ []) :
    (Ty.arrowMany ts .base).order = 1 + ts.foldr (fun τ acc ↦ max τ.order acc) 0 := by
  induction ts with
  | nil => contradiction
  | cons τ₁ rest ih =>
    cases rest with
    | nil =>
      simp only [Ty.arrowMany_cons, Ty.arrowMany_nil, Ty.order_arrow, Ty.order_base,
        List.foldr_cons, List.foldr_nil, Nat.max_zero]
      omega
    | cons τ₂ tail =>
      have hne : τ₂ :: tail ≠ [] := List.cons_ne_nil _ _
      rw [Ty.arrowMany_cons, Ty.order_arrow, ih hne]
      simp only [List.foldr_cons]
      omega

/-! ### Finite-Domain Typing Contexts (`main.tex:215`) -/

/-- A typing context `Γ : Var ⇀ Ty` with finite domain (`defn_typing`, `main.tex:215`). -/
structure Ctx (Var : Type*) where
  /-- The underlying partial function assigning optional types to variables. -/
  toFun : Var → Option Ty
  /-- The domain `{ X | (toFun X).isSome }` is finite. -/
  finite_dom : {X : Var | (toFun X).isSome}.Finite

instance {Var : Type*} : FunLike (Ctx Var) Var (Option Ty) where
  coe Γ := Γ.toFun
  coe_injective Γ₁ Γ₂ h := by cases Γ₁; cases Γ₂; congr

@[ext]
theorem Ctx.ext {Var : Type*} {Γ₁ Γ₂ : Ctx Var} (h : ∀ X, Γ₁ X = Γ₂ X) : Γ₁ = Γ₂ :=
  DFunLike.ext Γ₁ Γ₂ h

/-- The domain of a context `Γ`, i.e. the set of variables assigned a type by `Γ`. -/
def Ctx.dom {Var : Type*} (Γ : Ctx Var) : Set Var :=
  {X : Var | (Γ X).isSome}

theorem Ctx.dom_finite {Var : Type*} (Γ : Ctx Var) : Γ.dom.Finite :=
  Γ.finite_dom

theorem Ctx.mem_dom_iff {Var : Type*} (Γ : Ctx Var) (X : Var) :
    X ∈ Γ.dom ↔ ∃ τ : Ty, Γ X = some τ := by
  simp only [Ctx.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]

/-- The empty typing context `∅`. -/
def Ctx.empty {Var : Type*} : Ctx Var where
  toFun := fun _ ↦ none
  finite_dom := by simp

instance {Var : Type*} : EmptyCollection (Ctx Var) := ⟨Ctx.empty⟩

@[simp]
theorem Ctx.empty_apply {Var : Type*} (X : Var) : ((∅ : Ctx Var) : Var → Option Ty) X = none := by
  rfl

@[simp]
theorem Ctx.dom_empty {Var : Type*} : (∅ : Ctx Var).dom = ∅ := by
  ext X
  simp [Ctx.dom]

/-- Extend or update a context `Γ` with the binding `X : τ` (`Γ, X : τ`). -/
def Ctx.extend {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) (X : Var) (τ : Ty) : Ctx Var where
  toFun := Function.update Γ X (some τ)
  finite_dom := by
    refine (Γ.finite_dom.union (Set.finite_singleton X)).subset ?_
    intro Y hY
    simp only [Set.mem_ofPred_eq, Function.update_apply] at hY
    by_cases hYX : Y = X
    · exact Or.inr hYX
    · simp only [hYX, ↓reduceIte] at hY
      exact Or.inl hY

@[simp]
theorem Ctx.extend_apply_self {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) (X : Var) (τ : Ty) :
    (Γ.extend X τ) X = some τ := by
  change Function.update Γ X (some τ) X = some τ
  simp

@[simp]
theorem Ctx.extend_apply_of_ne {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) {X Y : Var}
    (τ : Ty) (h : Y ≠ X) : (Γ.extend X τ) Y = Γ Y := by
  change Function.update Γ X (some τ) Y = Γ Y
  simp [h]

theorem Ctx.dom_extend {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) (X : Var) (τ : Ty) :
    (Γ.extend X τ).dom = insert X Γ.dom := by
  ext Y
  by_cases hYX : Y = X
  · subst hYX
    simp [Ctx.mem_dom_iff]
  · simp [Ctx.mem_dom_iff, hYX]

theorem Ctx.notMem_dom_iff {Var : Type*} (Γ : Ctx Var) (X : Var) :
    X ∉ Γ.dom ↔ Γ X = none := by
  rw [Ctx.mem_dom_iff]
  cases h : Γ X <;> simp

theorem Ctx.extend_comm {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) {X Y : Var}
    (hXY : X ≠ Y) (τ₁ τ₂ : Ty) :
    (Γ.extend X τ₁).extend Y τ₂ = (Γ.extend Y τ₂).extend X τ₁ := by
  ext Z
  by_cases hZY : Z = Y
  · subst hZY
    simp [hXY.symm]
  · by_cases hZX : Z = X
    · subst hZX
      simp [hXY]
    · simp [hZY, hZX]

/-- Remove a variable `X` from a typing context `Γ`. -/
def Ctx.erase {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) (X : Var) : Ctx Var where
  toFun := Function.update Γ X none
  finite_dom := by
    refine Γ.finite_dom.subset ?_
    intro Y hY
    simp only [Set.mem_ofPred_eq, Function.update_apply] at hY
    by_cases hYX : Y = X
    · simp [hYX] at hY
    · simp only [hYX, ↓reduceIte] at hY
      exact hY

@[simp]
theorem Ctx.erase_apply_self {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) (X : Var) :
    (Γ.erase X) X = none := by
  change Function.update Γ X none X = none
  simp

@[simp]
theorem Ctx.erase_apply_of_ne {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) {X Y : Var}
    (h : Y ≠ X) : (Γ.erase X) Y = Γ Y := by
  change Function.update Γ X none Y = Γ Y
  simp [h]

theorem Ctx.notMem_dom_erase_self {Var : Type*} [DecidableEq Var] (Γ : Ctx Var) (X : Var) :
    X ∉ (Γ.erase X).dom := by
  rw [Ctx.notMem_dom_iff, Ctx.erase_apply_self]

theorem Ctx.extend_erase_of_eq {Var : Type*} [DecidableEq Var] {Γ : Ctx Var} {X : Var} {τ : Ty}
    (h : Γ X = some τ) : (Γ.erase X).extend X τ = Γ := by
  ext Y
  by_cases hYX : Y = X
  · subst hYX; simp [h]
  · simp [hYX]

/-! ### Raw Syntax and Canonical Locally Nameless Representation (`defn_syntax`) -/

/-- Raw (named) formulas of $\mathsf{HFL}_{\mathrm{Mod}}^{\mathbb{B}}$ before quotienting by
$\alpha$-equivalence (`defn_syntax`, `main.tex:195-205`). -/
inductive RawFormula (Var : Type u) (Mod : Type v) (arity : Mod → ℕ) : Type max u v
  /-- Logical truth `⊤`. -/
  | top : RawFormula Var Mod arity
  /-- Logical falsity `⊥`. -/
  | bot : RawFormula Var Mod arity
  /-- Variable `X`. -/
  | var : Var → RawFormula Var Mod arity
  /-- Conjunction `φ ∧ ψ`. -/
  | and : RawFormula Var Mod arity → RawFormula Var Mod arity → RawFormula Var Mod arity
  /-- Disjunction `φ ∨ ψ`. -/
  | or : RawFormula Var Mod arity → RawFormula Var Mod arity → RawFormula Var Mod arity
  /-- Modality application `♡(φ₁, ..., φₙ)` where `n = arity ♡`. -/
  | modal (m : Mod) : (Fin (arity m) → RawFormula Var Mod arity) → RawFormula Var Mod arity
  /-- Typed lambda abstraction `λ X^τ. φ`. -/
  | abs : Var → Ty → RawFormula Var Mod arity → RawFormula Var Mod arity
  /-- Application `φ ψ`. -/
  | app : RawFormula Var Mod arity → RawFormula Var Mod arity → RawFormula Var Mod arity
  /-- Least fixed point `μ X^τ. φ`. -/
  | mu : Var → Ty → RawFormula Var Mod arity → RawFormula Var Mod arity
  /-- Greatest fixed point `ν X^τ. φ`. -/
  | nu : Var → Ty → RawFormula Var Mod arity → RawFormula Var Mod arity

/-- Left-associative iterated application `φ₁ φ₂ ⋯ φₙ` on raw formulas (`main.tex:202`). -/
def RawFormula.appMany {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (φ : RawFormula Var Mod arity) (args : List (RawFormula Var Mod arity)) :
    RawFormula Var Mod arity :=
  args.foldl RawFormula.app φ

/-- The set of free variables of a raw formula. -/
def RawFormula.freeVars {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} :
    RawFormula Var Mod arity → Set Var
  | .top => ∅
  | .bot => ∅
  | .var X => {X}
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .modal _ args => ⋃ i, (args i).freeVars
  | .abs X _ φ => φ.freeVars \ {X}
  | .app φ ψ => φ.freeVars ∪ ψ.freeVars
  | .mu X _ φ => φ.freeVars \ {X}
  | .nu X _ φ => φ.freeVars \ {X}

theorem RawFormula.freeVars_finite {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (φ : RawFormula Var Mod arity) : φ.freeVars.Finite := by
  induction φ with
  | top | bot => exact Set.finite_empty
  | var X => exact Set.finite_singleton X
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | modal _ _ ih => exact Set.finite_iUnion ih
  | abs _ _ _ ih | mu _ _ _ ih | nu _ _ _ ih => exact ih.sdiff

/-- Canonical locally nameless representation of HFL formulas, where free variables retain their
names (`fvar`) and bound variables are represented by de Bruijn indices (`bvar`). Two raw formulas
are $\alpha$-equivalent if and only if they have the same canonical representation. -/
inductive CanonFormula (Var : Type u) (Mod : Type v) (arity : Mod → ℕ) : Type max u v
  /-- Logical truth `⊤`. -/
  | top : CanonFormula Var Mod arity
  /-- Logical falsity `⊥`. -/
  | bot : CanonFormula Var Mod arity
  /-- Free variable `X`. -/
  | fvar : Var → CanonFormula Var Mod arity
  /-- Bound variable at de Bruijn index `i`. -/
  | bvar : ℕ → CanonFormula Var Mod arity
  /-- Conjunction. -/
  | and : CanonFormula Var Mod arity → CanonFormula Var Mod arity → CanonFormula Var Mod arity
  /-- Disjunction. -/
  | or : CanonFormula Var Mod arity → CanonFormula Var Mod arity → CanonFormula Var Mod arity
  /-- Modality application. -/
  | modal (m : Mod) : (Fin (arity m) → CanonFormula Var Mod arity) → CanonFormula Var Mod arity
  /-- Typed lambda abstraction (binder name erased). -/
  | abs : Ty → CanonFormula Var Mod arity → CanonFormula Var Mod arity
  /-- Application. -/
  | app : CanonFormula Var Mod arity → CanonFormula Var Mod arity → CanonFormula Var Mod arity
  /-- Least fixed point (binder name erased). -/
  | mu : Ty → CanonFormula Var Mod arity → CanonFormula Var Mod arity
  /-- Greatest fixed point (binder name erased). -/
  | nu : Ty → CanonFormula Var Mod arity → CanonFormula Var Mod arity

/-- Bind all free occurrences of `X` at de Bruijn depth `k`. -/
def CanonFormula.closeVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (k : ℕ) (X : Var) : CanonFormula Var Mod arity → CanonFormula Var Mod arity
  | .top => .top
  | .bot => .bot
  | .fvar Y => if Y = X then .bvar k else .fvar Y
  | .bvar i => .bvar i
  | .and φ ψ => .and (φ.closeVar k X) (ψ.closeVar k X)
  | .or φ ψ => .or (φ.closeVar k X) (ψ.closeVar k X)
  | .modal m args => .modal m (fun i ↦ (args i).closeVar k X)
  | .abs τ φ => .abs τ (φ.closeVar (k + 1) X)
  | .app φ ψ => .app (φ.closeVar k X) (ψ.closeVar k X)
  | .mu τ φ => .mu τ (φ.closeVar (k + 1) X)
  | .nu τ φ => .nu τ (φ.closeVar (k + 1) X)

section CloseVarSimp

variable {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]

@[simp]
theorem CanonFormula.closeVar_top (k : ℕ) (X : Var) :
    (CanonFormula.top : CanonFormula Var Mod arity).closeVar k X = .top := by rfl

@[simp]
theorem CanonFormula.closeVar_bot (k : ℕ) (X : Var) :
    (CanonFormula.bot : CanonFormula Var Mod arity).closeVar k X = .bot := by rfl

@[simp]
theorem CanonFormula.closeVar_fvar (k : ℕ) (X Y : Var) :
    (CanonFormula.fvar Y : CanonFormula Var Mod arity).closeVar k X =
      if Y = X then .bvar k else .fvar Y := by rfl

@[simp]
theorem CanonFormula.closeVar_bvar (k : ℕ) (X : Var) (i : ℕ) :
    (CanonFormula.bvar i : CanonFormula Var Mod arity).closeVar k X = .bvar i := by rfl

@[simp]
theorem CanonFormula.closeVar_and (k : ℕ) (X : Var) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.and φ ψ).closeVar k X = .and (φ.closeVar k X) (ψ.closeVar k X) := by rfl

@[simp]
theorem CanonFormula.closeVar_or (k : ℕ) (X : Var) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.or φ ψ).closeVar k X = .or (φ.closeVar k X) (ψ.closeVar k X) := by rfl

@[simp]
theorem CanonFormula.closeVar_modal (k : ℕ) (X : Var) (m : Mod)
    (args : Fin (arity m) → CanonFormula Var Mod arity) :
    (CanonFormula.modal m args).closeVar k X = .modal m (fun i ↦ (args i).closeVar k X) := by rfl

@[simp]
theorem CanonFormula.closeVar_abs (k : ℕ) (X : Var) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.abs τ φ).closeVar k X = .abs τ (φ.closeVar (k + 1) X) := by rfl

@[simp]
theorem CanonFormula.closeVar_app (k : ℕ) (X : Var) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.app φ ψ).closeVar k X = .app (φ.closeVar k X) (ψ.closeVar k X) := by rfl

@[simp]
theorem CanonFormula.closeVar_mu (k : ℕ) (X : Var) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.mu τ φ).closeVar k X = .mu τ (φ.closeVar (k + 1) X) := by rfl

@[simp]
theorem CanonFormula.closeVar_nu (k : ℕ) (X : Var) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.nu τ φ).closeVar k X = .nu τ (φ.closeVar (k + 1) X) := by rfl

end CloseVarSimp

/-- Instantiate bound variable at de Bruijn depth `k` with free variable `X`. -/
def CanonFormula.openVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (k : ℕ) (X : Var) : CanonFormula Var Mod arity → CanonFormula Var Mod arity
  | .top => .top
  | .bot => .bot
  | .fvar Y => .fvar Y
  | .bvar i => if i = k then .fvar X else .bvar i
  | .and φ ψ => .and (φ.openVar k X) (ψ.openVar k X)
  | .or φ ψ => .or (φ.openVar k X) (ψ.openVar k X)
  | .modal m args => .modal m (fun i ↦ (args i).openVar k X)
  | .abs τ φ => .abs τ (φ.openVar (k + 1) X)
  | .app φ ψ => .app (φ.openVar k X) (ψ.openVar k X)
  | .mu τ φ => .mu τ (φ.openVar (k + 1) X)
  | .nu τ φ => .nu τ (φ.openVar (k + 1) X)

section OpenVarSimp

variable {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}

@[simp]
theorem CanonFormula.openVar_top (k : ℕ) (X : Var) :
    (CanonFormula.top : CanonFormula Var Mod arity).openVar k X = .top := by rfl

@[simp]
theorem CanonFormula.openVar_bot (k : ℕ) (X : Var) :
    (CanonFormula.bot : CanonFormula Var Mod arity).openVar k X = .bot := by rfl

@[simp]
theorem CanonFormula.openVar_fvar (k : ℕ) (X Y : Var) :
    (CanonFormula.fvar Y : CanonFormula Var Mod arity).openVar k X = .fvar Y := by rfl

@[simp]
theorem CanonFormula.openVar_bvar (k : ℕ) (X : Var) (i : ℕ) :
    (CanonFormula.bvar i : CanonFormula Var Mod arity).openVar k X =
      if i = k then .fvar X else .bvar i := by rfl

@[simp]
theorem CanonFormula.openVar_and (k : ℕ) (X : Var) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.and φ ψ).openVar k X = .and (φ.openVar k X) (ψ.openVar k X) := by rfl

@[simp]
theorem CanonFormula.openVar_or (k : ℕ) (X : Var) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.or φ ψ).openVar k X = .or (φ.openVar k X) (ψ.openVar k X) := by rfl

@[simp]
theorem CanonFormula.openVar_modal (k : ℕ) (X : Var) (m : Mod)
    (args : Fin (arity m) → CanonFormula Var Mod arity) :
    (CanonFormula.modal m args).openVar k X = .modal m (fun i ↦ (args i).openVar k X) := by rfl

@[simp]
theorem CanonFormula.openVar_abs (k : ℕ) (X : Var) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.abs τ φ).openVar k X = .abs τ (φ.openVar (k + 1) X) := by rfl

@[simp]
theorem CanonFormula.openVar_app (k : ℕ) (X : Var) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.app φ ψ).openVar k X = .app (φ.openVar k X) (ψ.openVar k X) := by rfl

@[simp]
theorem CanonFormula.openVar_mu (k : ℕ) (X : Var) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.mu τ φ).openVar k X = .mu τ (φ.openVar (k + 1) X) := by rfl

@[simp]
theorem CanonFormula.openVar_nu (k : ℕ) (X : Var) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.nu τ φ).openVar k X = .nu τ (φ.openVar (k + 1) X) := by rfl

end OpenVarSimp

/-- Structural depth of a canonical formula, invariant under `openVar`. -/
def CanonFormula.depth {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} :
    CanonFormula Var Mod arity → ℕ
  | .top | .bot | .fvar _ | .bvar _ => 0
  | .and φ ψ | .or φ ψ | .app φ ψ => max φ.depth ψ.depth + 1
  | .modal _ args => (Finset.univ.sup fun i ↦ (args i).depth) + 1
  | .abs _ φ | .mu _ φ | .nu _ φ => φ.depth + 1

section DepthSimp

variable {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}

@[simp]
theorem CanonFormula.depth_top : (CanonFormula.top : CanonFormula Var Mod arity).depth = 0 := by rfl

@[simp]
theorem CanonFormula.depth_bot : (CanonFormula.bot : CanonFormula Var Mod arity).depth = 0 := by rfl

@[simp]
theorem CanonFormula.depth_fvar (X : Var) :
    (CanonFormula.fvar X : CanonFormula Var Mod arity).depth = 0 := by rfl

@[simp]
theorem CanonFormula.depth_bvar (i : ℕ) :
    (CanonFormula.bvar i : CanonFormula Var Mod arity).depth = 0 := by rfl

@[simp]
theorem CanonFormula.depth_and (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.and φ ψ).depth = max φ.depth ψ.depth + 1 := by rfl

@[simp]
theorem CanonFormula.depth_or (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.or φ ψ).depth = max φ.depth ψ.depth + 1 := by rfl

@[simp]
theorem CanonFormula.depth_modal (m : Mod) (args : Fin (arity m) → CanonFormula Var Mod arity) :
    (CanonFormula.modal m args).depth = (Finset.univ.sup fun i ↦ (args i).depth) + 1 := by rfl

@[simp]
theorem CanonFormula.depth_abs (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.abs τ φ).depth = φ.depth + 1 := by rfl

@[simp]
theorem CanonFormula.depth_app (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.app φ ψ).depth = max φ.depth ψ.depth + 1 := by rfl

@[simp]
theorem CanonFormula.depth_mu (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.mu τ φ).depth = φ.depth + 1 := by rfl

@[simp]
theorem CanonFormula.depth_nu (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.nu τ φ).depth = φ.depth + 1 := by rfl

end DepthSimp

theorem CanonFormula.depth_openVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (k : ℕ) (X : Var) (c : CanonFormula Var Mod arity) :
    (c.openVar k X).depth = c.depth := by
  induction c generalizing k with
  | top | bot | fvar _ => rfl
  | bvar i => by_cases h : i = k <;> simp [h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | modal _ _ ih => simp [ih]
  | abs _ _ ih | mu _ _ ih | nu _ _ ih => simp [ih]

/-- The set of free variables appearing in a canonical formula. -/
def CanonFormula.fvars {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} :
    CanonFormula Var Mod arity → Set Var
  | .top | .bot | .bvar _ => ∅
  | .fvar X => {X}
  | .and φ ψ | .or φ ψ | .app φ ψ => φ.fvars ∪ ψ.fvars
  | .modal _ args => ⋃ i, (args i).fvars
  | .abs _ φ | .mu _ φ | .nu _ φ => φ.fvars

section FvarsSimp

variable {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}

@[simp]
theorem CanonFormula.fvars_top :
    (CanonFormula.top : CanonFormula Var Mod arity).fvars = ∅ := by rfl

@[simp]
theorem CanonFormula.fvars_bot :
    (CanonFormula.bot : CanonFormula Var Mod arity).fvars = ∅ := by rfl

@[simp]
theorem CanonFormula.fvars_bvar (i : ℕ) :
    (CanonFormula.bvar i : CanonFormula Var Mod arity).fvars = ∅ := by rfl

@[simp]
theorem CanonFormula.fvars_fvar (X : Var) :
    (CanonFormula.fvar X : CanonFormula Var Mod arity).fvars = {X} := by rfl

@[simp]
theorem CanonFormula.fvars_and (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.and φ ψ).fvars = φ.fvars ∪ ψ.fvars := by rfl

@[simp]
theorem CanonFormula.fvars_or (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.or φ ψ).fvars = φ.fvars ∪ ψ.fvars := by rfl

@[simp]
theorem CanonFormula.fvars_modal (m : Mod) (args : Fin (arity m) → CanonFormula Var Mod arity) :
    (CanonFormula.modal m args).fvars = ⋃ i, (args i).fvars := by rfl

@[simp]
theorem CanonFormula.fvars_abs (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.abs τ φ).fvars = φ.fvars := by rfl

@[simp]
theorem CanonFormula.fvars_app (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.app φ ψ).fvars = φ.fvars ∪ ψ.fvars := by rfl

@[simp]
theorem CanonFormula.fvars_mu (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.mu τ φ).fvars = φ.fvars := by rfl

@[simp]
theorem CanonFormula.fvars_nu (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.nu τ φ).fvars = φ.fvars := by rfl

end FvarsSimp

theorem CanonFormula.closeVar_openVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (k : ℕ) (X : Var) {c : CanonFormula Var Mod arity} (hX : X ∉ c.fvars) :
    (c.openVar k X).closeVar k X = c := by
  induction c generalizing k with
  | top | bot => rfl
  | fvar Y =>
    have hYX : Y ≠ X := fun h ↦ hX (h ▸ rfl)
    simp [hYX]
  | bvar i =>
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
    simp only [CanonFormula.openVar_and, CanonFormula.closeVar_and,
      CanonFormula.openVar_or, CanonFormula.closeVar_or,
      CanonFormula.openVar_app, CanonFormula.closeVar_app]
    rw [ih₁ k (fun hm ↦ hX (Or.inl hm)), ih₂ k (fun hm ↦ hX (Or.inr hm))]
  | modal _ _ ih =>
    simp only [CanonFormula.openVar_modal, CanonFormula.closeVar_modal]
    congr 1; funext i
    exact ih i k (fun hm ↦ hX (Set.mem_iUnion.mpr ⟨i, hm⟩))
  | abs _ _ ih | mu _ _ ih | nu _ _ ih =>
    simp only [CanonFormula.openVar_abs, CanonFormula.closeVar_abs,
      CanonFormula.openVar_mu, CanonFormula.closeVar_mu,
      CanonFormula.openVar_nu, CanonFormula.closeVar_nu]
    rw [ih (k + 1) hX]

/-- List of all subterms (including itself) of a canonical formula. -/
def CanonFormula.subtermsList {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} :
    CanonFormula Var Mod arity → List (CanonFormula Var Mod arity)
  | c@(.top) => [c]
  | c@(.bot) => [c]
  | c@(.fvar _) => [c]
  | c@(.bvar _) => [c]
  | c@(.and φ ψ) => c :: (φ.subtermsList ++ ψ.subtermsList)
  | c@(.or φ ψ) => c :: (φ.subtermsList ++ ψ.subtermsList)
  | c@(.modal _ args) => c :: (List.ofFn fun i ↦ (args i).subtermsList).flatten
  | c@(.abs _ φ) => c :: φ.subtermsList
  | c@(.app φ ψ) => c :: (φ.subtermsList ++ ψ.subtermsList)
  | c@(.mu _ φ) => c :: φ.subtermsList
  | c@(.nu _ φ) => c :: φ.subtermsList

theorem CanonFormula.self_mem_subtermsList {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (c : CanonFormula Var Mod arity) : c ∈ c.subtermsList := by
  cases c <;> simp [CanonFormula.subtermsList]

section SubtermsSimp

variable {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}

@[simp]
theorem CanonFormula.subtermsList_top :
    (CanonFormula.top : CanonFormula Var Mod arity).subtermsList = [.top] := by rfl

@[simp]
theorem CanonFormula.subtermsList_bot :
    (CanonFormula.bot : CanonFormula Var Mod arity).subtermsList = [.bot] := by rfl

@[simp]
theorem CanonFormula.subtermsList_fvar (X : Var) :
    (CanonFormula.fvar X : CanonFormula Var Mod arity).subtermsList = [.fvar X] := by rfl

@[simp]
theorem CanonFormula.subtermsList_bvar (i : ℕ) :
    (CanonFormula.bvar i : CanonFormula Var Mod arity).subtermsList = [.bvar i] := by rfl

@[simp]
theorem CanonFormula.subtermsList_and (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.and φ ψ).subtermsList = .and φ ψ :: (φ.subtermsList ++ ψ.subtermsList) := by rfl

@[simp]
theorem CanonFormula.subtermsList_or (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.or φ ψ).subtermsList = .or φ ψ :: (φ.subtermsList ++ ψ.subtermsList) := by rfl

@[simp]
theorem CanonFormula.subtermsList_modal (m : Mod)
    (args : Fin (arity m) → CanonFormula Var Mod arity) :
    (CanonFormula.modal m args).subtermsList =
      .modal m args :: (List.ofFn fun i ↦ (args i).subtermsList).flatten := by rfl

@[simp]
theorem CanonFormula.subtermsList_abs (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.abs τ φ).subtermsList = .abs τ φ :: φ.subtermsList := by rfl

@[simp]
theorem CanonFormula.subtermsList_app (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.app φ ψ).subtermsList = .app φ ψ :: (φ.subtermsList ++ ψ.subtermsList) := by rfl

@[simp]
theorem CanonFormula.subtermsList_mu (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.mu τ φ).subtermsList = .mu τ φ :: φ.subtermsList := by rfl

@[simp]
theorem CanonFormula.subtermsList_nu (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.nu τ φ).subtermsList = .nu τ φ :: φ.subtermsList := by rfl

end SubtermsSimp

theorem CanonFormula.fvars_finite {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (c : CanonFormula Var Mod arity) : c.fvars.Finite := by
  induction c with
  | top | bot | bvar _ => exact Set.finite_empty
  | fvar X => exact Set.finite_singleton X
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | modal _ _ ih => exact Set.finite_iUnion ih
  | abs _ _ ih | mu _ _ ih | nu _ _ ih => exact ih

/-- A canonical formula is locally closed at binder depth `d` when every bound variable index
is strictly less than `d`. -/
def CanonFormula.IsLocallyClosedAt {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} :
    ℕ → CanonFormula Var Mod arity → Prop
  | _, .top => True
  | _, .bot => True
  | _, .fvar _ => True
  | d, .bvar i => i < d
  | d, .and φ ψ => φ.IsLocallyClosedAt d ∧ ψ.IsLocallyClosedAt d
  | d, .or φ ψ => φ.IsLocallyClosedAt d ∧ ψ.IsLocallyClosedAt d
  | d, .modal _ args => ∀ i, (args i).IsLocallyClosedAt d
  | d, .abs _ φ => φ.IsLocallyClosedAt (d + 1)
  | d, .app φ ψ => φ.IsLocallyClosedAt d ∧ ψ.IsLocallyClosedAt d
  | d, .mu _ φ => φ.IsLocallyClosedAt (d + 1)
  | d, .nu _ φ => φ.IsLocallyClosedAt (d + 1)

section IsLocallyClosedAtSimp

variable {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}

@[simp]
theorem CanonFormula.isLocallyClosedAt_top (d : ℕ) :
    (CanonFormula.top : CanonFormula Var Mod arity).IsLocallyClosedAt d := by trivial

@[simp]
theorem CanonFormula.isLocallyClosedAt_bot (d : ℕ) :
    (CanonFormula.bot : CanonFormula Var Mod arity).IsLocallyClosedAt d := by trivial

@[simp]
theorem CanonFormula.isLocallyClosedAt_fvar (d : ℕ) (X : Var) :
    (CanonFormula.fvar X : CanonFormula Var Mod arity).IsLocallyClosedAt d := by trivial

@[simp]
theorem CanonFormula.isLocallyClosedAt_bvar (d i : ℕ) :
    (CanonFormula.bvar i : CanonFormula Var Mod arity).IsLocallyClosedAt d ↔ i < d := by rfl

theorem CanonFormula.isLocallyClosedAt_and (d : ℕ) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.and φ ψ).IsLocallyClosedAt d ↔
      φ.IsLocallyClosedAt d ∧ ψ.IsLocallyClosedAt d := by rfl

theorem CanonFormula.isLocallyClosedAt_or (d : ℕ) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.or φ ψ).IsLocallyClosedAt d ↔
      φ.IsLocallyClosedAt d ∧ ψ.IsLocallyClosedAt d := by rfl

theorem CanonFormula.isLocallyClosedAt_modal (d : ℕ) (m : Mod)
    (args : Fin (arity m) → CanonFormula Var Mod arity) :
    (CanonFormula.modal m args).IsLocallyClosedAt d ↔ ∀ i, (args i).IsLocallyClosedAt d := by rfl

@[simp]
theorem CanonFormula.isLocallyClosedAt_abs (d : ℕ) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.abs τ φ).IsLocallyClosedAt d ↔ φ.IsLocallyClosedAt (d + 1) := by rfl

theorem CanonFormula.isLocallyClosedAt_app (d : ℕ) (φ ψ : CanonFormula Var Mod arity) :
    (CanonFormula.app φ ψ).IsLocallyClosedAt d ↔
      φ.IsLocallyClosedAt d ∧ ψ.IsLocallyClosedAt d := by rfl

@[simp]
theorem CanonFormula.isLocallyClosedAt_mu (d : ℕ) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.mu τ φ).IsLocallyClosedAt d ↔ φ.IsLocallyClosedAt (d + 1) := by rfl

@[simp]
theorem CanonFormula.isLocallyClosedAt_nu (d : ℕ) (τ : Ty) (φ : CanonFormula Var Mod arity) :
    (CanonFormula.nu τ φ).IsLocallyClosedAt d ↔ φ.IsLocallyClosedAt (d + 1) := by rfl

end IsLocallyClosedAtSimp

/-- A canonical formula is closed at binder depth `d` when it has no free variables and every
bound variable index is strictly less than `d`. -/
def CanonFormula.IsClosedAt {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (d : ℕ) (c : CanonFormula Var Mod arity) : Prop :=
  c.fvars = ∅ ∧ c.IsLocallyClosedAt d

/-- Translate a raw formula to canonical form under a stack `env` of enclosing bound variables
(from innermost to outermost). -/
def RawFormula.toCanon {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (env : List Var) : RawFormula Var Mod arity → CanonFormula Var Mod arity
  | .top => .top
  | .bot => .bot
  | .var X =>
    match env.idxOf? X with
    | some i => .bvar i
    | none => .fvar X
  | .and φ ψ => .and (φ.toCanon env) (ψ.toCanon env)
  | .or φ ψ => .or (φ.toCanon env) (ψ.toCanon env)
  | .modal m args => .modal m (fun i ↦ (args i).toCanon env)
  | .abs X τ φ => .abs τ (φ.toCanon (X :: env))
  | .app φ ψ => .app (φ.toCanon env) (ψ.toCanon env)
  | .mu X τ φ => .mu τ (φ.toCanon (X :: env))
  | .nu X τ φ => .nu τ (φ.toCanon (X :: env))

section RawToCanonSimp

variable {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]

@[simp]
theorem RawFormula.toCanon_top (env : List Var) :
    (RawFormula.top : RawFormula Var Mod arity).toCanon env = .top := by rfl

@[simp]
theorem RawFormula.toCanon_bot (env : List Var) :
    (RawFormula.bot : RawFormula Var Mod arity).toCanon env = .bot := by rfl

@[simp]
theorem RawFormula.toCanon_var_nil (X : Var) :
    (RawFormula.var X : RawFormula Var Mod arity).toCanon [] = .fvar X := by rfl

@[simp]
theorem RawFormula.toCanon_and (env : List Var) (φ ψ : RawFormula Var Mod arity) :
    (RawFormula.and φ ψ).toCanon env = .and (φ.toCanon env) (ψ.toCanon env) := by rfl

@[simp]
theorem RawFormula.toCanon_or (env : List Var) (φ ψ : RawFormula Var Mod arity) :
    (RawFormula.or φ ψ).toCanon env = .or (φ.toCanon env) (ψ.toCanon env) := by rfl

@[simp]
theorem RawFormula.toCanon_modal (env : List Var) (m : Mod)
    (args : Fin (arity m) → RawFormula Var Mod arity) :
    (RawFormula.modal m args).toCanon env = .modal m (fun i ↦ (args i).toCanon env) := by rfl

@[simp]
theorem RawFormula.toCanon_abs (env : List Var) (X : Var) (τ : Ty)
    (φ : RawFormula Var Mod arity) :
    (RawFormula.abs X τ φ).toCanon env = .abs τ (φ.toCanon (X :: env)) := by rfl

@[simp]
theorem RawFormula.toCanon_app (env : List Var) (φ ψ : RawFormula Var Mod arity) :
    (RawFormula.app φ ψ).toCanon env = .app (φ.toCanon env) (ψ.toCanon env) := by rfl

@[simp]
theorem RawFormula.toCanon_mu (env : List Var) (X : Var) (τ : Ty)
    (φ : RawFormula Var Mod arity) :
    (RawFormula.mu X τ φ).toCanon env = .mu τ (φ.toCanon (X :: env)) := by rfl

@[simp]
theorem RawFormula.toCanon_nu (env : List Var) (X : Var) (τ : Ty)
    (φ : RawFormula Var Mod arity) :
    (RawFormula.nu X τ φ).toCanon env = .nu τ (φ.toCanon (X :: env)) := by rfl

end RawToCanonSimp

private lemma idxOf?_lt_length {α : Type*} [DecidableEq α] {l : List α} {x : α} {i : ℕ}
    (h : l.idxOf? x = some i) : i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.idxOf?_cons] at h
    by_cases hxh : hd = x
    · simp only [hxh, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact Nat.zero_lt_succ _
    · simp only [beq_eq_false_iff_ne.mpr hxh, Bool.false_eq_true, ↓reduceIte] at h
      cases htl : tl.idxOf? x with
      | none => simp [htl] at h
      | some j =>
        simp only [htl, Option.map_some, Option.some.injEq] at h
        subst h; exact Nat.succ_lt_succ (ih htl)

private lemma mem_of_idxOf?_eq {α : Type*} [DecidableEq α] {l : List α} {x : α} {i : ℕ}
    (h : l.idxOf? x = some i) : x ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.idxOf?_cons] at h
    by_cases hxh : hd = x
    · subst hxh; exact List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr hxh, Bool.false_eq_true, ↓reduceIte] at h
      cases htl : tl.idxOf? x with
      | none => simp [htl] at h
      | some j => exact List.mem_cons_of_mem _ (ih htl)

private lemma idxOf?_append_singleton {α : Type*} [DecidableEq α] (l : List α) (a x : α) :
    (l ++ [a]).idxOf? x =
      match l.idxOf? x with
      | some i => some i
      | none => if x = a then some l.length else none := by
  induction l with
  | nil =>
    by_cases h : x = a
    · subst h; simp [List.idxOf?_cons]
    · simp [List.idxOf?_cons, beq_eq_false_iff_ne.mpr (Ne.symm h), h]
  | cons hd tl ih =>
    by_cases h : x = hd
    · subst h; simp [List.idxOf?_cons]
    · simp only [List.cons_append, List.idxOf?_cons, beq_eq_false_iff_ne.mpr (Ne.symm h),
        Bool.false_eq_true, ↓reduceIte, ih, List.length_cons]
      cases htl : tl.idxOf? x with
      | some i => rfl
      | none =>
        by_cases hxa : x = a
        · simp [hxa]
        · simp [hxa]

theorem RawFormula.toCanon_append_singleton {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (env : List Var) (X : Var) (r : RawFormula Var Mod arity) :
    r.toCanon (env ++ [X]) = (r.toCanon env).closeVar env.length X := by
  induction r generalizing env with
  | top => rfl
  | bot => rfl
  | var Y =>
    simp only [RawFormula.toCanon, idxOf?_append_singleton]
    cases h : env.idxOf? Y with
    | some i => rfl
    | none =>
      by_cases hYX : Y = X <;> simp [CanonFormula.closeVar, hYX]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | modal m args ih =>
    simp only [RawFormula.toCanon_modal, CanonFormula.closeVar_modal]
    congr 1; funext i; exact ih i env
  | abs Z τ φ ih =>
    simpa [RawFormula.toCanon_abs, CanonFormula.closeVar_abs] using ih (Z :: env)
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mu Z τ φ ih =>
    simpa [RawFormula.toCanon_mu, CanonFormula.closeVar_mu] using ih (Z :: env)
  | nu Z τ φ ih =>
    simpa [RawFormula.toCanon_nu, CanonFormula.closeVar_nu] using ih (Z :: env)

theorem RawFormula.toCanon_singleton {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (X : Var) (r : RawFormula Var Mod arity) :
    r.toCanon [X] = (r.toCanon []).closeVar 0 X :=
  RawFormula.toCanon_append_singleton [] X r

theorem RawFormula.toCanon_isLocallyClosedAt {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (env : List Var) (r : RawFormula Var Mod arity) :
    (r.toCanon env).IsLocallyClosedAt env.length := by
  induction r generalizing env with
  | top | bot => trivial
  | var Y =>
    simp only [RawFormula.toCanon]
    cases h : env.idxOf? Y with
    | none => trivial
    | some i =>
      exact idxOf?_lt_length h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => exact ⟨ih₁ env, ih₂ env⟩
  | modal _ _ ih => intro i; exact ih i env
  | abs Z _ _ ih | mu Z _ _ ih | nu Z _ _ ih => exact ih (Z :: env)

theorem RawFormula.fvars_toCanon {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (env : List Var) (r : RawFormula Var Mod arity) :
    (r.toCanon env).fvars = r.freeVars \ {X | X ∈ env} := by
  induction r generalizing env with
  | top | bot => simp [RawFormula.freeVars]
  | var Y =>
    ext Z
    simp only [RawFormula.toCanon, RawFormula.freeVars, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    cases h : env.idxOf? Y with
    | some i =>
      have hmem : Y ∈ env := mem_of_idxOf?_eq h
      simp only [CanonFormula.fvars_bvar, Set.mem_empty_iff_false, false_iff, not_and, not_not]
      rintro rfl
      exact hmem
    | none =>
      have hnmem : Y ∉ env := List.idxOf?_eq_none_iff.mp h
      simp only [CanonFormula.fvars_fvar, Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨rfl, hnmem⟩
      · rintro ⟨rfl, _⟩; rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
    simp [RawFormula.freeVars, ih₁, ih₂, Set.union_sdiff_distrib]
  | modal _ _ ih =>
    ext Z
    simp [RawFormula.freeVars, ih]
  | abs X _ φ ih | mu X _ φ ih | nu X _ φ ih =>
    ext Z
    simp only [RawFormula.toCanon_abs, RawFormula.toCanon_mu, RawFormula.toCanon_nu,
      CanonFormula.fvars_abs, CanonFormula.fvars_mu,
      CanonFormula.fvars_nu, RawFormula.freeVars, ih (X :: env),
      Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, not_or, Set.mem_singleton_iff]
    tauto

theorem CanonFormula.fvars_closeVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (k : ℕ) (X : Var) (c : CanonFormula Var Mod arity) :
    (c.closeVar k X).fvars = c.fvars \ {X} := by
  induction c generalizing k with
  | top | bot | bvar _ => simp
  | fvar Y =>
    by_cases h : Y = X
    · subst h; simp
    · ext Z
      simp only [CanonFormula.closeVar_fvar, h, ↓reduceIte, CanonFormula.fvars_fvar,
        Set.mem_singleton_iff, Set.mem_sdiff, iff_self_and]
      rintro rfl
      exact h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂, Set.union_sdiff_distrib]
  | modal _ _ ih =>
    ext Z; simp [ih]
  | abs _ _ ih | mu _ _ ih | nu _ _ ih =>
    simp [ih]

theorem CanonFormula.isLocallyClosedAt_closeVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] {d : ℕ} (X : Var) {c : CanonFormula Var Mod arity}
    (hc : c.IsLocallyClosedAt d) : (c.closeVar d X).IsLocallyClosedAt (d + 1) := by
  induction c generalizing d with
  | top | bot => trivial
  | fvar Y =>
    by_cases h : Y = X
    · simp [h]
    · simp [h]
  | bvar i =>
    exact Nat.lt_succ_of_lt hc
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | modal _ _ ih =>
    intro i; exact ih i (hc i)
  | abs _ _ ih | mu _ _ ih | nu _ _ ih =>
    exact ih hc

private lemma idxOf?_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.idxOf? l[i] = some i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    rw [List.nodup_cons] at hl
    cases i with
    | zero => simp [List.idxOf?_cons]
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hne : tl[j] ≠ hd := fun heq ↦ hl.1 (heq ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, List.idxOf?_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_eq_true, ↓reduceIte, ih hl.2 hj]
      rfl

theorem exists_rawFormula_toCanon_env {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] (c : CanonFormula Var Mod arity) :
    ∀ (env : List Var), env.Nodup → (∀ X ∈ env, X ∉ c.fvars) →
      c.IsLocallyClosedAt env.length →
      ∃ r : RawFormula Var Mod arity, r.toCanon env = c := by
  induction c with
  | top => intro env _ _ _; exact ⟨.top, rfl⟩
  | bot => intro env _ _ _; exact ⟨.bot, rfl⟩
  | fvar X =>
    intro env _ hdisj _
    refine ⟨.var X, ?_⟩
    have hnmem : X ∉ env := fun hm ↦ hdisj X hm rfl
    simp [RawFormula.toCanon, List.idxOf?_eq_none_iff.mpr hnmem]
  | bvar i =>
    intro env hnd _ hlt
    refine ⟨.var env[i], ?_⟩
    simp [RawFormula.toCanon, idxOf?_getElem_of_nodup hnd hlt]
  | and φ ψ ih₁ ih₂ =>
    intro env hnd hdisj hlc
    obtain ⟨r₁, hr₁⟩ := ih₁ env hnd (fun X hX hmem ↦ hdisj X hX (Or.inl hmem)) hlc.1
    obtain ⟨r₂, hr₂⟩ := ih₂ env hnd (fun X hX hmem ↦ hdisj X hX (Or.inr hmem)) hlc.2
    exact ⟨.and r₁ r₂, by simp [hr₁, hr₂]⟩
  | or φ ψ ih₁ ih₂ =>
    intro env hnd hdisj hlc
    obtain ⟨r₁, hr₁⟩ := ih₁ env hnd (fun X hX hmem ↦ hdisj X hX (Or.inl hmem)) hlc.1
    obtain ⟨r₂, hr₂⟩ := ih₂ env hnd (fun X hX hmem ↦ hdisj X hX (Or.inr hmem)) hlc.2
    exact ⟨.or r₁ r₂, by simp [hr₁, hr₂]⟩
  | app φ ψ ih₁ ih₂ =>
    intro env hnd hdisj hlc
    obtain ⟨r₁, hr₁⟩ := ih₁ env hnd (fun X hX hmem ↦ hdisj X hX (Or.inl hmem)) hlc.1
    obtain ⟨r₂, hr₂⟩ := ih₂ env hnd (fun X hX hmem ↦ hdisj X hX (Or.inr hmem)) hlc.2
    exact ⟨.app r₁ r₂, by simp [hr₁, hr₂]⟩
  | modal m args ih =>
    intro env hnd hdisj hlc
    have hch : ∀ i, ∃ r : RawFormula Var Mod arity, r.toCanon env = args i := fun i ↦
      ih i env hnd (fun X hX hmem ↦ hdisj X hX (Set.mem_iUnion.mpr ⟨i, hmem⟩)) (hlc i)
    choose rs hrs using hch
    exact ⟨.modal m rs, by simp [hrs]⟩
  | abs τ body ih =>
    intro env hnd hdisj hlc
    have hfin : ({X | X ∈ env} ∪ body.fvars).Finite :=
      (Set.finite_mem_finset env.toFinset |>.subset (by intro x hx; simpa using hx)).union
        body.fvars_finite
    obtain ⟨X, hX⟩ := hfin.exists_notMem
    have hXenv : X ∉ env := fun hm ↦ hX (Or.inl hm)
    have hXfvars : X ∉ body.fvars := fun hm ↦ hX (Or.inr hm)
    have hnd' : (X :: env).Nodup := List.nodup_cons.mpr ⟨hXenv, hnd⟩
    have hdisj' : ∀ Y ∈ X :: env, Y ∉ body.fvars := by
      intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact hXfvars
      · exact hdisj Y hY'
    obtain ⟨r, hr⟩ := ih (X :: env) hnd' hdisj' hlc
    exact ⟨.abs X τ r, by simp [hr]⟩
  | mu τ body ih =>
    intro env hnd hdisj hlc
    have hfin : ({X | X ∈ env} ∪ body.fvars).Finite :=
      (Set.finite_mem_finset env.toFinset |>.subset (by intro x hx; simpa using hx)).union
        body.fvars_finite
    obtain ⟨X, hX⟩ := hfin.exists_notMem
    have hXenv : X ∉ env := fun hm ↦ hX (Or.inl hm)
    have hXfvars : X ∉ body.fvars := fun hm ↦ hX (Or.inr hm)
    have hnd' : (X :: env).Nodup := List.nodup_cons.mpr ⟨hXenv, hnd⟩
    have hdisj' : ∀ Y ∈ X :: env, Y ∉ body.fvars := by
      intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact hXfvars
      · exact hdisj Y hY'
    obtain ⟨r, hr⟩ := ih (X :: env) hnd' hdisj' hlc
    exact ⟨.mu X τ r, by simp [hr]⟩
  | nu τ body ih =>
    intro env hnd hdisj hlc
    have hfin : ({X | X ∈ env} ∪ body.fvars).Finite :=
      (Set.finite_mem_finset env.toFinset |>.subset (by intro x hx; simpa using hx)).union
        body.fvars_finite
    obtain ⟨X, hX⟩ := hfin.exists_notMem
    have hXenv : X ∉ env := fun hm ↦ hX (Or.inl hm)
    have hXfvars : X ∉ body.fvars := fun hm ↦ hX (Or.inr hm)
    have hnd' : (X :: env).Nodup := List.nodup_cons.mpr ⟨hXenv, hnd⟩
    have hdisj' : ∀ Y ∈ X :: env, Y ∉ body.fvars := by
      intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact hXfvars
      · exact hdisj Y hY'
    obtain ⟨r, hr⟩ := ih (X :: env) hnd' hdisj' hlc
    exact ⟨.nu X τ r, by simp [hr]⟩

theorem exists_rawFormula_toCanon {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] (c : CanonFormula Var Mod arity)
    (hc : c.IsLocallyClosedAt 0) :
    ∃ r : RawFormula Var Mod arity, r.toCanon [] = c :=
  exists_rawFormula_toCanon_env c [] List.nodup_nil (by simp) hc

/-! ### $\alpha$-Equivalence and Quotiented Formulas (`defn_syntax`, `main.tex:195-205`) -/

/-- Two raw formulas are $\alpha$-equivalent when they have the same canonical locally nameless
representation. -/
def AlphaEquiv {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ ψ : RawFormula Var Mod arity) : Prop :=
  φ.toCanon [] = ψ.toCanon []

theorem alphaEquiv_iff {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    {φ ψ : RawFormula Var Mod arity} :
    AlphaEquiv φ ψ ↔ φ.toCanon [] = ψ.toCanon [] := by rfl

/-- The setoid of $\alpha$-equivalence on raw formulas. -/
def alphaSetoid (Var : Type u) (Mod : Type v) (arity : Mod → ℕ) [DecidableEq Var] :
    Setoid (RawFormula Var Mod arity) where
  r := AlphaEquiv
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Formulas of $\mathsf{HFL}_{\mathrm{Mod}}^{\mathbb{B}}$ identified up to $\alpha$-equivalence
(`defn_syntax`, `main.tex:195-205`). -/
def Formula (Var : Type u) (Mod : Type v) (arity : Mod → ℕ) [DecidableEq Var] : Type max u v :=
  Quotient (alphaSetoid Var Mod arity)

/-- Embed a raw formula into `Formula` as its $\alpha$-equivalence class. -/
def Formula.ofRaw {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (r : RawFormula Var Mod arity) : Formula Var Mod arity :=
  Quotient.mk (alphaSetoid Var Mod arity) r

/-- The canonical locally nameless form of an $\alpha$-equivalence class of formulas. -/
def Formula.toCanon {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Formula Var Mod arity → CanonFormula Var Mod arity :=
  Quotient.lift (RawFormula.toCanon []) (fun _ _ h ↦ h)

@[simp]
theorem Formula.toCanon_ofRaw {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (r : RawFormula Var Mod arity) : (Formula.ofRaw r).toCanon = r.toCanon [] := by rfl

theorem Formula.toCanon_injective {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] : Function.Injective (@Formula.toCanon Var Mod arity _) := by
  intro φ ψ h
  refine Quotient.inductionOn₂ φ ψ (fun r₁ r₂ h' ↦ Quotient.sound h') h

/-- Extensionality for formulas up to $\alpha$-equivalence: two formulas are equal iff their
canonical representations coincide. -/
@[ext]
theorem Formula.ext {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    {φ ψ : Formula Var Mod arity} (h : φ.toCanon = ψ.toCanon) : φ = ψ :=
  Formula.toCanon_injective h

theorem Formula.toCanon_isLocallyClosedAt {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (φ : Formula Var Mod arity) : φ.toCanon.IsLocallyClosedAt 0 :=
  Quotient.inductionOn φ fun r ↦ RawFormula.toCanon_isLocallyClosedAt [] r

/-- Logical truth `⊤` in `Formula`. -/
def Formula.top {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Formula Var Mod arity :=
  Formula.ofRaw .top

/-- Logical falsity `⊥` in `Formula`. -/
def Formula.bot {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Formula Var Mod arity :=
  Formula.ofRaw .bot

/-- Variable formula `X` in `Formula`. -/
def Formula.var {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] (X : Var) :
    Formula Var Mod arity :=
  Formula.ofRaw (.var X)

/-- Conjunction `φ ∧ ψ` in `Formula`. -/
def Formula.and {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Formula Var Mod arity → Formula Var Mod arity → Formula Var Mod arity :=
  Quotient.lift₂ (fun r₁ r₂ ↦ Formula.ofRaw (.and r₁ r₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (by
      change CanonFormula.and _ _ = CanonFormula.and _ _
      rw [h₁, h₂])

/-- Disjunction `φ ∨ ψ` in `Formula`. -/
def Formula.or {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Formula Var Mod arity → Formula Var Mod arity → Formula Var Mod arity :=
  Quotient.lift₂ (fun r₁ r₂ ↦ Formula.ofRaw (.or r₁ r₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (by
      change CanonFormula.or _ _ = CanonFormula.or _ _
      rw [h₁, h₂])

/-- Modality application `♡(φ₁, ..., φₙ)` in `Formula`. -/
noncomputable def Formula.modal {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (m : Mod) (args : Fin (arity m) → Formula Var Mod arity) : Formula Var Mod arity :=
  Formula.ofRaw (.modal m (fun i ↦ Quotient.out (args i)))

/-- Typed lambda abstraction `λ X^τ. φ` in `Formula`. -/
def Formula.abs {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (X : Var) (τ : Ty) : Formula Var Mod arity → Formula Var Mod arity :=
  Quotient.lift (fun r ↦ Formula.ofRaw (.abs X τ r)) fun r₁ r₂ h ↦
    Quotient.sound (by
      change CanonFormula.abs τ (r₁.toCanon [X]) = CanonFormula.abs τ (r₂.toCanon [X])
      rw [RawFormula.toCanon_singleton, RawFormula.toCanon_singleton, h])

/-- Application `φ ψ` in `Formula`. -/
def Formula.app {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Formula Var Mod arity → Formula Var Mod arity → Formula Var Mod arity :=
  Quotient.lift₂ (fun r₁ r₂ ↦ Formula.ofRaw (.app r₁ r₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (by
      change CanonFormula.app _ _ = CanonFormula.app _ _
      rw [h₁, h₂])

/-- Least fixed point `μ X^τ. φ` in `Formula`. -/
def Formula.mu {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (X : Var) (τ : Ty) : Formula Var Mod arity → Formula Var Mod arity :=
  Quotient.lift (fun r ↦ Formula.ofRaw (.mu X τ r)) fun r₁ r₂ h ↦
    Quotient.sound (by
      change CanonFormula.mu τ (r₁.toCanon [X]) = CanonFormula.mu τ (r₂.toCanon [X])
      rw [RawFormula.toCanon_singleton, RawFormula.toCanon_singleton, h])

/-- Greatest fixed point `ν X^τ. φ` in `Formula`. -/
def Formula.nu {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (X : Var) (τ : Ty) : Formula Var Mod arity → Formula Var Mod arity :=
  Quotient.lift (fun r ↦ Formula.ofRaw (.nu X τ r)) fun r₁ r₂ h ↦
    Quotient.sound (by
      change CanonFormula.nu τ (r₁.toCanon [X]) = CanonFormula.nu τ (r₂.toCanon [X])
      rw [RawFormula.toCanon_singleton, RawFormula.toCanon_singleton, h])

/-- Left-associative iterated application `φ₁ φ₂ ⋯ φₙ` (`main.tex:202`). -/
def Formula.appMany {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) (args : List (Formula Var Mod arity)) :
    Formula Var Mod arity :=
  args.foldl Formula.app φ

/-- Finite disjunction of a list of formulas, defaulting to `⊥` on the empty list. -/
def Formula.bigOr {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    List (Formula Var Mod arity) → Formula Var Mod arity
  | [] => Formula.bot
  | [φ] => φ
  | φ :: ψ :: rest => Formula.or φ (Formula.bigOr (ψ :: rest))

@[simp]
theorem Formula.bigOr_nil {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    (Formula.bigOr [] : Formula Var Mod arity) = Formula.bot := by rfl

@[simp]
theorem Formula.bigOr_singleton {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) : Formula.bigOr [φ] = φ := by rfl

@[simp]
theorem Formula.bigOr_cons_cons {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ ψ : Formula Var Mod arity) (rest : List (Formula Var Mod arity)) :
    Formula.bigOr (φ :: ψ :: rest) = Formula.or φ (Formula.bigOr (ψ :: rest)) := by rfl

@[simp]
theorem Formula.toCanon_top {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    (Formula.top : Formula Var Mod arity).toCanon = .top := by rfl

@[simp]
theorem Formula.toCanon_bot {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    (Formula.bot : Formula Var Mod arity).toCanon = .bot := by rfl

@[simp]
theorem Formula.toCanon_var {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (X : Var) : (Formula.var X : Formula Var Mod arity).toCanon = .fvar X := by rfl

@[simp]
theorem Formula.toCanon_and {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ ψ : Formula Var Mod arity) : (φ.and ψ).toCanon = .and φ.toCanon ψ.toCanon :=
  Quotient.inductionOn₂ φ ψ fun _ _ ↦ rfl

@[simp]
theorem Formula.toCanon_or {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ ψ : Formula Var Mod arity) : (φ.or ψ).toCanon = .or φ.toCanon ψ.toCanon :=
  Quotient.inductionOn₂ φ ψ fun _ _ ↦ rfl

@[simp]
theorem Formula.toCanon_modal {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (m : Mod) (args : Fin (arity m) → Formula Var Mod arity) :
    (Formula.modal m args).toCanon = .modal m (fun i ↦ (args i).toCanon) := by
  simp only [Formula.modal, Formula.toCanon_ofRaw, RawFormula.toCanon_modal]
  congr 1; funext i
  exact congrArg Formula.toCanon (Quotient.out_eq (s := alphaSetoid Var Mod arity) (args i))

@[simp]
theorem Formula.toCanon_abs {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (X : Var) (τ : Ty) (φ : Formula Var Mod arity) :
    (Formula.abs X τ φ).toCanon = .abs τ (φ.toCanon.closeVar 0 X) :=
  Quotient.inductionOn φ fun r ↦ by
    change CanonFormula.abs τ (r.toCanon [X]) = CanonFormula.abs τ ((r.toCanon []).closeVar 0 X)
    rw [RawFormula.toCanon_singleton]

@[simp]
theorem Formula.toCanon_app {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ ψ : Formula Var Mod arity) : (φ.app ψ).toCanon = .app φ.toCanon ψ.toCanon :=
  Quotient.inductionOn₂ φ ψ fun _ _ ↦ rfl

@[simp]
theorem Formula.toCanon_mu {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (X : Var) (τ : Ty) (φ : Formula Var Mod arity) :
    (Formula.mu X τ φ).toCanon = .mu τ (φ.toCanon.closeVar 0 X) :=
  Quotient.inductionOn φ fun r ↦ by
    change CanonFormula.mu τ (r.toCanon [X]) = CanonFormula.mu τ ((r.toCanon []).closeVar 0 X)
    rw [RawFormula.toCanon_singleton]

@[simp]
theorem Formula.toCanon_nu {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (X : Var) (τ : Ty) (φ : Formula Var Mod arity) :
    (Formula.nu X τ φ).toCanon = .nu τ (φ.toCanon.closeVar 0 X) :=
  Quotient.inductionOn φ fun r ↦ by
    change CanonFormula.nu τ (r.toCanon [X]) = CanonFormula.nu τ ((r.toCanon []).closeVar 0 X)
    rw [RawFormula.toCanon_singleton]

/-- Free variables of a formula (invariant under $\alpha$-equivalence). -/
def Formula.freeVars {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) : Set Var :=
  φ.toCanon.fvars

theorem Formula.freeVars_eq_fvars {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) : φ.freeVars = φ.toCanon.fvars := by rfl

theorem Formula.freeVars_ofRaw {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (r : RawFormula Var Mod arity) : (Formula.ofRaw r).freeVars = r.freeVars := by
  simp [Formula.freeVars, RawFormula.fvars_toCanon]

/-- A formula is closed if it has no free variables (`main.tex:298`). -/
def Formula.IsClosed {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) : Prop :=
  φ.freeVars = ∅

theorem Formula.isClosed_iff {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) : φ.IsClosed ↔ φ.freeVars = ∅ := by rfl

theorem Formula.isClosed_iff_toCanon {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (φ : Formula Var Mod arity) :
    φ.IsClosed ↔ φ.toCanon.IsClosedAt 0 :=
  ⟨fun h ↦ ⟨h, φ.toCanon_isLocallyClosedAt⟩, fun h ↦ h.1⟩

end Papers.arxiv_2607_19160
