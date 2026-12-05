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

public import Papers.arxiv_2607_19160.Syntax
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Type System, Unique Types, and Formula Order of Coalgebraic HFL

This module formalizes the type judgement system (`defn_typing`, `main.tex:214-299`),
the uniqueness of types and derivations up to $\alpha$-equivalence (`main.tex:301`),
and the order of closed well-typed formulas together with the four worked examples
(`main.tex:303-320`) from Section 2 of Tay, Beohar, and Grellois (`arXiv:2607.19160`).

## Main definitions

- `HasType`: the ten inductive typing rules of `defn_typing` (`main.tex:214-299`).
- `CanonDeriv`, `RawTypeDeriv`: syntax-directed canonical and raw derivation trees.
- `Formula.WellTyped`, `Formula.ClosedHasType`, `Formula.order`: well-typedness and order
  (`main.tex:298-308`).

## Main results

- `hasType_iff_nonempty_canonDeriv`: equivalence between `HasType` and `CanonDeriv`.
- `unique_types`, `unique_derivation_up_to_alpha`: uniqueness of types and derivations up to
  $\alpha$-equivalence (`main.tex:301`).
- `order_example_one` through `order_example_four`: verification of all four examples
  (`main.tex:312-320`).
-/

public section

namespace Papers.arxiv_2607_19160

universe u v

/-! ### Typing Rules (`defn_typing`, `main.tex:214-299`) -/

/-- The type judgement relation `Γ ⊢ φ : τ` on $\alpha$-equivalence classes of formulas
(`defn_typing`, `main.tex:214-299`). -/
inductive HasType {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Ctx Var → Formula Var Mod arity → Ty → Prop
  /-- Rule `⊤`: `Γ ⊢ ⊤ : •`. -/
  | top (Γ : Ctx Var) : HasType Γ Formula.top .base
  /-- Rule `⊥`: `Γ ⊢ ⊥ : •`. -/
  | bot (Γ : Ctx Var) : HasType Γ Formula.bot .base
  /-- Rule `var`: `Γ, X : τ ⊢ X : τ` for `X ∉ dom(Γ)`. -/
  | var (Γ : Ctx Var) (X : Var) (τ : Ty) (hX : X ∉ Γ.dom) :
      HasType (Γ.extend X τ) (Formula.var X) τ
  /-- Rule `∧`: conjunction of base-typed formulas. -/
  | and {Γ : Ctx Var} {φ ψ : Formula Var Mod arity} :
      HasType Γ φ .base → HasType Γ ψ .base → HasType Γ (φ.and ψ) .base
  /-- Rule `∨`: disjunction of base-typed formulas. -/
  | or {Γ : Ctx Var} {φ ψ : Formula Var Mod arity} :
      HasType Γ φ .base → HasType Γ ψ .base → HasType Γ (φ.or ψ) .base
  /-- Rule `♡`: `n`-ary modality applied to `n` base-typed formulas. -/
  | modal {Γ : Ctx Var} {m : Mod} {args : Fin (arity m) → Formula Var Mod arity} :
      (∀ i, HasType Γ (args i) .base) → HasType Γ (Formula.modal m args) .base
  /-- Rule `λabs`: `Γ, X : τ₁ ⊢ φ : τ₂` with `X ∉ dom(Γ)` yields `Γ ⊢ λ X^{τ₁}. φ : τ₁ → τ₂`. -/
  | abs {Γ : Ctx Var} {X : Var} {τ₁ τ₂ : Ty} {φ : Formula Var Mod arity} (hX : X ∉ Γ.dom) :
      HasType (Γ.extend X τ₁) φ τ₂ → HasType Γ (Formula.abs X τ₁ φ) (.arrow τ₁ τ₂)
  /-- Rule `λapp`: application of a function formula to an argument formula. -/
  | app {Γ : Ctx Var} {φ ψ : Formula Var Mod arity} {τ₁ τ₂ : Ty} :
      HasType Γ φ (.arrow τ₁ τ₂) → HasType Γ ψ τ₁ → HasType Γ (φ.app ψ) τ₂
  /-- Rule `μ`: least fixed point `Γ ⊢ μ X^τ. φ : τ` for `X ∉ dom(Γ)`. -/
  | mu {Γ : Ctx Var} {X : Var} {τ : Ty} {φ : Formula Var Mod arity} (hX : X ∉ Γ.dom) :
      HasType (Γ.extend X τ) φ τ → HasType Γ (Formula.mu X τ φ) τ
  /-- Rule `ν`: greatest fixed point `Γ ⊢ ν X^τ. φ : τ` for `X ∉ dom(Γ)`. -/
  | nu {Γ : Ctx Var} {X : Var} {τ : Ty} {φ : Formula Var Mod arity} (hX : X ∉ Γ.dom) :
      HasType (Γ.extend X τ) φ τ → HasType Γ (Formula.nu X τ φ) τ

/-- A formula is well-typed if `Γ ⊢ φ : τ` is derivable for some context `Γ` and type `τ`
(`main.tex:298`). -/
def Formula.WellTyped {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) : Prop :=
  ∃ (Γ : Ctx Var) (τ : Ty), HasType Γ φ τ

/-- A closed formula `φ` has type `τ` when `∅ ⊢ φ : τ` is derivable (`main.tex:298`). -/
def Formula.ClosedHasType {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) (τ : Ty) : Prop :=
  φ.IsClosed ∧ HasType ∅ φ τ

/-- Helper typing rule for variable lookup when `Γ X = some τ`. -/
theorem HasType.var_of_eq {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    {Γ : Ctx Var} {X : Var} {τ : Ty} (h : Γ X = some τ) :
    HasType Γ (Formula.var X : Formula Var Mod arity) τ := by
  rw [← Ctx.extend_erase_of_eq h]
  exact HasType.var (Γ.erase X) X τ (Ctx.notMem_dom_erase_self Γ X)

/-- Typing rule for finite disjunction `Formula.bigOr`. -/
theorem HasType.bigOr {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    {Γ : Ctx Var} {l : List (Formula Var Mod arity)}
    (hl : ∀ φ ∈ l, HasType Γ φ .base) : HasType Γ (Formula.bigOr l) .base := by
  match l with
  | [] => rw [Formula.bigOr_nil]; exact HasType.bot Γ
  | [φ] => rw [Formula.bigOr_singleton]; exact hl φ (by simp)
  | φ :: ψ :: rest =>
    rw [Formula.bigOr_cons_cons]
    exact HasType.or (hl φ (by simp))
      (HasType.bigOr fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ))

/-! ### Canonical Derivations and Unique Types (`main.tex:301`) -/

/-- Syntax-directed canonical derivation trees on locally nameless formulas, used both to prove
uniqueness of types and derivations up to $\alpha$-equivalence (`main.tex:301`) and to define
coalgebraic semantics canonically without arbitrary binder choices. -/
inductive CanonDeriv {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} (Γ : Ctx Var) :
    List Ty → CanonFormula Var Mod arity → Ty → Type max u v
  /-- Truth derivation. -/
  | top (Δ : List Ty) : CanonDeriv Γ Δ .top .base
  /-- Falsity derivation. -/
  | bot (Δ : List Ty) : CanonDeriv Γ Δ .bot .base
  /-- Free-variable derivation. -/
  | fvar (Δ : List Ty) {X : Var} {τ : Ty} (h : Γ X = some τ) :
      CanonDeriv Γ Δ (.fvar X) τ
  /-- Bound-variable derivation. -/
  | bvar {Δ : List Ty} {i : ℕ} {τ : Ty} (h : Δ[i]? = some τ) :
      CanonDeriv Γ Δ (.bvar i) τ
  /-- Conjunction derivation. -/
  | and {Δ : List Ty} {φ ψ : CanonFormula Var Mod arity} :
      CanonDeriv Γ Δ φ .base → CanonDeriv Γ Δ ψ .base → CanonDeriv Γ Δ (.and φ ψ) .base
  /-- Disjunction derivation. -/
  | or {Δ : List Ty} {φ ψ : CanonFormula Var Mod arity} :
      CanonDeriv Γ Δ φ .base → CanonDeriv Γ Δ ψ .base → CanonDeriv Γ Δ (.or φ ψ) .base
  /-- Modality derivation. -/
  | modal {Δ : List Ty} {m : Mod}
      {args : Fin (arity m) → CanonFormula Var Mod arity} :
      (∀ i, CanonDeriv Γ Δ (args i) .base) → CanonDeriv Γ Δ (.modal m args) .base
  /-- Lambda-abstraction derivation. -/
  | abs {Δ : List Ty} {τ₁ τ₂ : Ty} {φ : CanonFormula Var Mod arity} :
      CanonDeriv Γ (τ₁ :: Δ) φ τ₂ → CanonDeriv Γ Δ (.abs τ₁ φ) (.arrow τ₁ τ₂)
  /-- Application derivation. -/
  | app {Δ : List Ty} {φ ψ : CanonFormula Var Mod arity} {τ₁ τ₂ : Ty} :
      CanonDeriv Γ Δ φ (.arrow τ₁ τ₂) → CanonDeriv Γ Δ ψ τ₁ → CanonDeriv Γ Δ (.app φ ψ) τ₂
  /-- Least fixed-point derivation. -/
  | mu {Δ : List Ty} {τ : Ty} {φ : CanonFormula Var Mod arity} :
      CanonDeriv Γ (τ :: Δ) φ τ → CanonDeriv Γ Δ (.mu τ φ) τ
  /-- Greatest fixed-point derivation. -/
  | nu {Δ : List Ty} {τ : Ty} {φ : CanonFormula Var Mod arity} :
      CanonDeriv Γ (τ :: Δ) φ τ → CanonDeriv Γ Δ (.nu τ φ) τ

/-- Every canonical formula has at most one type in a given context `(Γ, Δ)`. -/
theorem CanonDeriv.unique_type {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    {Γ : Ctx Var} {Δ : List Ty} {c : CanonFormula Var Mod arity} {τ₁ τ₂ : Ty}
    (d₁ : CanonDeriv Γ Δ c τ₁) (d₂ : CanonDeriv Γ Δ c τ₂) : τ₁ = τ₂ := by
  induction d₁ generalizing τ₂ with
  | top => cases d₂; rfl
  | bot => cases d₂; rfl
  | fvar _ h₁ =>
    cases d₂ with
    | fvar _ h₂ => exact Option.some.inj (h₁.symm.trans h₂)
  | bvar h₁ =>
    cases d₂ with
    | bvar h₂ => exact Option.some.inj (h₁.symm.trans h₂)
  | and _ _ => cases d₂; rfl
  | or _ _ => cases d₂; rfl
  | modal _ => cases d₂; rfl
  | abs _ ih =>
    cases d₂ with
    | abs d₂' => exact congrArg (Ty.arrow _) (ih d₂')
  | app _ _ ih₁ _ =>
    cases d₂ with
    | app d₂f _ =>
      have hEq := ih₁ d₂f
      injection hEq
  | mu _ => cases d₂; rfl
  | nu _ => cases d₂; rfl

/-- Canonical derivation trees are unique (`Subsingleton`). -/
instance {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    (Γ : Ctx Var) (Δ : List Ty) (c : CanonFormula Var Mod arity) (τ : Ty) :
    Subsingleton (CanonDeriv Γ Δ c τ) where
  allEq d₁ d₂ := by
    induction d₁ with
    | top => cases d₂; rfl
    | bot => cases d₂; rfl
    | fvar => cases d₂; rfl
    | bvar => cases d₂; rfl
    | and _ _ ih₁ ih₂ =>
      cases d₂ with
      | and e₁ e₂ => rw [ih₁ e₁, ih₂ e₂]
    | or _ _ ih₁ ih₂ =>
      cases d₂ with
      | or e₁ e₂ => rw [ih₁ e₁, ih₂ e₂]
    | modal _ ih =>
      cases d₂ with
      | modal es => congr; funext i; exact ih i (es i)
    | abs _ ih =>
      cases d₂ with
      | abs e => rw [ih e]
    | app d₁f d₁a ih₁ ih₂ =>
      cases d₂ with
      | app d₂f d₂a =>
        have hτ : _ = _ := d₁a.unique_type d₂a
        subst hτ
        rw [ih₁ d₂f, ih₂ d₂a]
    | mu _ ih =>
      cases d₂ with
      | mu e => rw [ih e]
    | nu _ ih =>
      cases d₂ with
      | nu e => rw [ih e]

/-- Every canonical derivation enforces local closedness at depth `Δ.length`. -/
theorem CanonDeriv.isLocallyClosedAt {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    {Γ : Ctx Var} {Δ : List Ty} {c : CanonFormula Var Mod arity} {τ : Ty}
    (d : CanonDeriv Γ Δ c τ) : c.IsLocallyClosedAt Δ.length := by
  induction d with
  | top | bot | fvar => simp
  | bvar h =>
    exact (CanonFormula.isLocallyClosedAt_bvar _ _).mpr (List.getElem?_eq_some_iff.mp h).1
  | and _ _ ih₁ ih₂ => exact (CanonFormula.isLocallyClosedAt_and _ _ _).mpr ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact (CanonFormula.isLocallyClosedAt_or _ _ _).mpr ⟨ih₁, ih₂⟩
  | app _ _ ih₁ ih₂ => exact (CanonFormula.isLocallyClosedAt_app _ _ _).mpr ⟨ih₁, ih₂⟩
  | modal _ ih => exact (CanonFormula.isLocallyClosedAt_modal _ _ _).mpr ih
  | abs _ ih => exact (CanonFormula.isLocallyClosedAt_abs _ _ _).mpr ih
  | mu _ ih => exact (CanonFormula.isLocallyClosedAt_mu _ _ _).mpr ih
  | nu _ ih => exact (CanonFormula.isLocallyClosedAt_nu _ _ _).mpr ih

/-- Every free variable of a canonically typed formula lies in `Γ.dom`. -/
theorem CanonDeriv.fvars_subset_dom {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    {Γ : Ctx Var} {Δ : List Ty} {c : CanonFormula Var Mod arity} {τ : Ty}
    (d : CanonDeriv Γ Δ c τ) : c.fvars ⊆ Γ.dom := by
  induction d with
  | top | bot | bvar => simp
  | fvar _ h =>
    intro Y hY
    rw [CanonFormula.fvars_fvar, Set.mem_singleton_iff] at hY
    subst hY
    exact (Ctx.mem_dom_iff _ _).mpr ⟨_, h⟩
  | and _ _ ih₁ ih₂ => rw [CanonFormula.fvars_and]; exact Set.union_subset ih₁ ih₂
  | or _ _ ih₁ ih₂ => rw [CanonFormula.fvars_or]; exact Set.union_subset ih₁ ih₂
  | app _ _ ih₁ ih₂ => rw [CanonFormula.fvars_app]; exact Set.union_subset ih₁ ih₂
  | modal _ ih => rw [CanonFormula.fvars_modal]; exact Set.iUnion_subset ih
  | abs _ ih => rw [CanonFormula.fvars_abs]; exact ih
  | mu _ ih => rw [CanonFormula.fvars_mu]; exact ih
  | nu _ ih => rw [CanonFormula.fvars_nu]; exact ih

/-- Bind a free variable `X ∉ dom(Γ)` into the tail of the bound-variable stack `Δ`. -/
noncomputable def CanonDeriv.closeVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] {Γ : Ctx Var} {X : Var} {τX : Ty} (hX : X ∉ Γ.dom)
    {Δ : List Ty} {c : CanonFormula Var Mod arity} {τ : Ty}
    (d : CanonDeriv (Γ.extend X τX) Δ c τ) :
    CanonDeriv Γ (Δ ++ [τX]) (c.closeVar Δ.length X) τ := by
  induction d with
  | top => simpa using CanonDeriv.top (Γ := Γ) _
  | bot => simpa using CanonDeriv.bot (Γ := Γ) _
  | fvar Δ' hY =>
    rename_i Y τY
    by_cases hYX : Y = X
    · subst hYX
      rw [Ctx.extend_apply_self] at hY
      have hτ : τX = τY := Option.some.inj hY
      subst hτ
      simp only [CanonFormula.closeVar_fvar, ↓reduceIte]
      exact .bvar (by simp)
    · rw [Ctx.extend_apply_of_ne _ _ hYX] at hY
      simp only [CanonFormula.closeVar_fvar, hYX, ↓reduceIte]
      exact .fvar _ hY
  | bvar hI =>
    have hlt : _ < _ := (List.getElem?_eq_some_iff.mp hI).1
    simpa using CanonDeriv.bvar (Γ := Γ) (by rw [List.getElem?_append_left hlt]; exact hI)
  | and _ _ ih₁ ih₂ => simpa using CanonDeriv.and ih₁ ih₂
  | or _ _ ih₁ ih₂ => simpa using CanonDeriv.or ih₁ ih₂
  | modal _ ih => simpa using CanonDeriv.modal ih
  | abs _ ih => simpa using CanonDeriv.abs ih
  | app _ _ ih₁ ih₂ => simpa using CanonDeriv.app ih₁ ih₂
  | mu _ ih => simpa using CanonDeriv.mu ih
  | nu _ ih => simpa using CanonDeriv.nu ih

private noncomputable def CanonDeriv.openVarAux {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] {Γ : Ctx Var} {X : Var} {τX : Ty} (hX : X ∉ Γ.dom)
    {Δ₀ : List Ty} {c : CanonFormula Var Mod arity} {τ : Ty}
    (d : CanonDeriv Γ Δ₀ c τ) :
    ∀ (Δ : List Ty), Δ₀ = Δ ++ [τX] →
      CanonDeriv (Γ.extend X τX) Δ (c.openVar Δ.length X) τ := by
  induction d with
  | top => intro Δ _; simpa using CanonDeriv.top (Γ := Γ.extend X τX) _
  | bot => intro Δ _; simpa using CanonDeriv.bot (Γ := Γ.extend X τX) _
  | fvar _ hY =>
    rename_i Y τY
    intro Δ _
    have hYX : Y ≠ X := fun heq ↦ hX (heq ▸ (Ctx.mem_dom_iff _ _).mpr ⟨τY, hY⟩)
    simpa using CanonDeriv.fvar (Γ := Γ.extend X τX) _
      (by rw [Ctx.extend_apply_of_ne _ _ hYX]; exact hY)
  | bvar hI =>
    rename_i Δ' i τ'
    intro Δ hΔ
    subst hΔ
    by_cases hEq : i = Δ.length
    · subst hEq
      simp only [CanonFormula.openVar_bvar, ↓reduceIte]
      have hτ : τX = τ' := by simpa using hI
      subst hτ
      exact .fvar _ (Ctx.extend_apply_self _ _ _)
    · simp only [CanonFormula.openVar_bvar, hEq, ↓reduceIte]
      have hlt : i < Δ.length := by
        have hlt' : i < (Δ ++ [τX]).length := (List.getElem?_eq_some_iff.mp hI).1
        simp only [List.length_append, List.length_singleton] at hlt'
        omega
      rw [List.getElem?_append_left hlt] at hI
      exact .bvar hI
  | and _ _ ih₁ ih₂ => intro Δ hΔ; simpa using CanonDeriv.and (ih₁ Δ hΔ) (ih₂ Δ hΔ)
  | or _ _ ih₁ ih₂ => intro Δ hΔ; simpa using CanonDeriv.or (ih₁ Δ hΔ) (ih₂ Δ hΔ)
  | modal _ ih => intro Δ hΔ; simpa using CanonDeriv.modal fun i ↦ ih i Δ hΔ
  | abs _ ih =>
    rename_i τ₁ _ _ _
    intro Δ hΔ
    simpa using CanonDeriv.abs (ih (τ₁ :: Δ) (by simpa using congrArg (τ₁ :: ·) hΔ))
  | app _ _ ih₁ ih₂ => intro Δ hΔ; simpa using CanonDeriv.app (ih₁ Δ hΔ) (ih₂ Δ hΔ)
  | mu _ ih =>
    rename_i τ₁ _ _
    intro Δ hΔ
    simpa using CanonDeriv.mu (ih (τ₁ :: Δ) (by simpa using congrArg (τ₁ :: ·) hΔ))
  | nu _ ih =>
    rename_i τ₁ _ _
    intro Δ hΔ
    simpa using CanonDeriv.nu (ih (τ₁ :: Δ) (by simpa using congrArg (τ₁ :: ·) hΔ))

/-- Instantiate the outermost tail bound variable `Δ.length` of a canonical derivation with a
fresh free variable `X ∉ dom(Γ)`. -/
noncomputable def CanonDeriv.openVar {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] {Γ : Ctx Var} {X : Var} {τX : Ty} (hX : X ∉ Γ.dom)
    {Δ : List Ty} {c : CanonFormula Var Mod arity} {τ : Ty}
    (d : CanonDeriv Γ (Δ ++ [τX]) c τ) :
    CanonDeriv (Γ.extend X τX) Δ (c.openVar Δ.length X) τ :=
  CanonDeriv.openVarAux hX d Δ rfl

private theorem hasType_of_canonDeriv_aux {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] :
    ∀ (n : ℕ) {Γ : Ctx Var} {φ : Formula Var Mod arity} {τ : Ty},
      φ.toCanon.depth ≤ n → Nonempty (CanonDeriv Γ [] φ.toCanon τ) → HasType Γ φ τ := by
  intro n
  induction n with
  | zero =>
    intro Γ φ τ hdepth ⟨d⟩
    cases hc : φ.toCanon with
    | top =>
      rw [hc] at d; cases d
      rw [Formula.ext (hc.trans Formula.toCanon_top.symm)]
      exact HasType.top Γ
    | bot =>
      rw [hc] at d; cases d
      rw [Formula.ext (hc.trans Formula.toCanon_bot.symm)]
      exact HasType.bot Γ
    | fvar X =>
      rw [hc] at d
      cases d with
      | fvar _ hX =>
        rw [Formula.ext (hc.trans (Formula.toCanon_var X).symm)]
        exact HasType.var_of_eq hX
    | bvar i =>
      rw [hc] at d
      cases d with
      | bvar hI => simp at hI
    | and _ _ => simp [hc] at hdepth
    | or _ _ => simp [hc] at hdepth
    | modal _ _ => simp [hc] at hdepth
    | abs _ _ => simp [hc] at hdepth
    | app _ _ => simp [hc] at hdepth
    | mu _ _ => simp [hc] at hdepth
    | nu _ _ => simp [hc] at hdepth
  | succ k ih =>
    intro Γ φ τ hdepth ⟨d⟩
    cases hc : φ.toCanon with
    | top =>
      rw [hc] at d; cases d
      rw [Formula.ext (hc.trans Formula.toCanon_top.symm)]
      exact HasType.top Γ
    | bot =>
      rw [hc] at d; cases d
      rw [Formula.ext (hc.trans Formula.toCanon_bot.symm)]
      exact HasType.bot Γ
    | fvar X =>
      rw [hc] at d
      cases d with
      | fvar _ hX =>
        rw [Formula.ext (hc.trans (Formula.toCanon_var X).symm)]
        exact HasType.var_of_eq hX
    | bvar i =>
      rw [hc] at d
      cases d with
      | bvar hI => simp at hI
    | and c₁ c₂ =>
      rw [hc] at d hdepth
      cases d with
      | and d₁ d₂ =>
        obtain ⟨r₁, hr₁⟩ := exists_rawFormula_toCanon c₁ d₁.isLocallyClosedAt
        obtain ⟨r₂, hr₂⟩ := exists_rawFormula_toCanon c₂ d₂.isLocallyClosedAt
        have hEq : φ = (Formula.ofRaw r₁).and (Formula.ofRaw r₂) := by
          ext; simp [hc, hr₁, hr₂]
        rw [hEq]
        simp only [CanonFormula.depth_and] at hdepth
        exact HasType.and
          (ih (by rw [Formula.toCanon_ofRaw, hr₁]; omega) ⟨by rwa [Formula.toCanon_ofRaw, hr₁]⟩)
          (ih (by rw [Formula.toCanon_ofRaw, hr₂]; omega) ⟨by rwa [Formula.toCanon_ofRaw, hr₂]⟩)
    | or c₁ c₂ =>
      rw [hc] at d hdepth
      cases d with
      | or d₁ d₂ =>
        obtain ⟨r₁, hr₁⟩ := exists_rawFormula_toCanon c₁ d₁.isLocallyClosedAt
        obtain ⟨r₂, hr₂⟩ := exists_rawFormula_toCanon c₂ d₂.isLocallyClosedAt
        have hEq : φ = (Formula.ofRaw r₁).or (Formula.ofRaw r₂) := by
          ext; simp [hc, hr₁, hr₂]
        rw [hEq]
        simp only [CanonFormula.depth_or] at hdepth
        exact HasType.or
          (ih (by rw [Formula.toCanon_ofRaw, hr₁]; omega) ⟨by rwa [Formula.toCanon_ofRaw, hr₁]⟩)
          (ih (by rw [Formula.toCanon_ofRaw, hr₂]; omega) ⟨by rwa [Formula.toCanon_ofRaw, hr₂]⟩)
    | modal m args =>
      rw [hc] at d hdepth
      cases d with
      | modal ds =>
        have hch : ∀ i, ∃ r : RawFormula Var Mod arity, r.toCanon [] = args i := fun i ↦
          exists_rawFormula_toCanon (args i) (ds i).isLocallyClosedAt
        choose rs hrs using hch
        have hEq : φ = Formula.modal m (fun i ↦ Formula.ofRaw (rs i)) := by
          ext; simp [hc, hrs]
        rw [hEq]
        simp only [CanonFormula.depth_modal] at hdepth
        refine HasType.modal fun i ↦ ih ?_ ⟨by rw [Formula.toCanon_ofRaw, hrs i]; exact ds i⟩
        rw [Formula.toCanon_ofRaw, hrs i]
        have hle : (args i).depth ≤ Finset.univ.sup fun j ↦ (args j).depth :=
          Finset.le_sup (f := fun j ↦ (args j).depth) (Finset.mem_univ i)
        omega
    | abs τ₁ body =>
      rw [hc] at d hdepth
      cases d with
      | abs d' =>
        obtain ⟨X, hX⟩ := Γ.dom_finite.exists_notMem
        have hXfvars : X ∉ body.fvars := fun hm ↦ hX (d'.fvars_subset_dom hm)
        have d'' : CanonDeriv (Γ.extend X τ₁) [] (body.openVar 0 X) _ :=
          CanonDeriv.openVar (Δ := []) hX d'
        obtain ⟨r, hr⟩ := exists_rawFormula_toCanon (body.openVar 0 X) d''.isLocallyClosedAt
        have hEq : φ = Formula.abs X τ₁ (Formula.ofRaw r) := by
          ext
          simp only [hc, Formula.toCanon_abs, Formula.toCanon_ofRaw, hr]
          rw [CanonFormula.closeVar_openVar 0 X hXfvars]
        rw [hEq]
        simp only [CanonFormula.depth_abs] at hdepth
        refine HasType.abs hX (ih ?_ ⟨by rw [Formula.toCanon_ofRaw, hr]; exact d''⟩)
        rw [Formula.toCanon_ofRaw, hr, CanonFormula.depth_openVar]
        omega
    | app c₁ c₂ =>
      rw [hc] at d hdepth
      cases d with
      | app d₁ d₂ =>
        obtain ⟨r₁, hr₁⟩ := exists_rawFormula_toCanon c₁ d₁.isLocallyClosedAt
        obtain ⟨r₂, hr₂⟩ := exists_rawFormula_toCanon c₂ d₂.isLocallyClosedAt
        have hEq : φ = (Formula.ofRaw r₁).app (Formula.ofRaw r₂) := by
          ext; simp [hc, hr₁, hr₂]
        rw [hEq]
        simp only [CanonFormula.depth_app] at hdepth
        exact HasType.app
          (ih (by rw [Formula.toCanon_ofRaw, hr₁]; omega)
            ⟨by rw [Formula.toCanon_ofRaw, hr₁]; exact d₁⟩)
          (ih (by rw [Formula.toCanon_ofRaw, hr₂]; omega)
            ⟨by rw [Formula.toCanon_ofRaw, hr₂]; exact d₂⟩)
    | mu τ₁ body =>
      rw [hc] at d hdepth
      cases d with
      | mu d' =>
        obtain ⟨X, hX⟩ := Γ.dom_finite.exists_notMem
        have hXfvars : X ∉ body.fvars := fun hm ↦ hX (d'.fvars_subset_dom hm)
        have d'' : CanonDeriv (Γ.extend X τ) [] (body.openVar 0 X) τ :=
          CanonDeriv.openVar (Δ := []) hX d'
        obtain ⟨r, hr⟩ := exists_rawFormula_toCanon (body.openVar 0 X) d''.isLocallyClosedAt
        have hEq : φ = Formula.mu X τ (Formula.ofRaw r) := by
          ext
          simp only [hc, Formula.toCanon_mu, Formula.toCanon_ofRaw, hr]
          rw [CanonFormula.closeVar_openVar 0 X hXfvars]
        rw [hEq]
        simp only [CanonFormula.depth_mu] at hdepth
        refine HasType.mu hX (ih ?_ ⟨by rw [Formula.toCanon_ofRaw, hr]; exact d''⟩)
        rw [Formula.toCanon_ofRaw, hr, CanonFormula.depth_openVar]
        omega
    | nu τ₁ body =>
      rw [hc] at d hdepth
      cases d with
      | nu d' =>
        obtain ⟨X, hX⟩ := Γ.dom_finite.exists_notMem
        have hXfvars : X ∉ body.fvars := fun hm ↦ hX (d'.fvars_subset_dom hm)
        have d'' : CanonDeriv (Γ.extend X τ) [] (body.openVar 0 X) τ :=
          CanonDeriv.openVar (Δ := []) hX d'
        obtain ⟨r, hr⟩ := exists_rawFormula_toCanon (body.openVar 0 X) d''.isLocallyClosedAt
        have hEq : φ = Formula.nu X τ (Formula.ofRaw r) := by
          ext
          simp only [hc, Formula.toCanon_nu, Formula.toCanon_ofRaw, hr]
          rw [CanonFormula.closeVar_openVar 0 X hXfvars]
        rw [hEq]
        simp only [CanonFormula.depth_nu] at hdepth
        refine HasType.nu hX (ih ?_ ⟨by rw [Formula.toCanon_ofRaw, hr]; exact d''⟩)
        rw [Formula.toCanon_ofRaw, hr, CanonFormula.depth_openVar]
        omega

/-- Equivalence between the inductive type judgement `HasType Γ φ τ` (`defn_typing`) and the
existence of a canonical locally nameless derivation `CanonDeriv Γ [] φ.toCanon τ`. -/
theorem hasType_iff_nonempty_canonDeriv {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] {Γ : Ctx Var} {φ : Formula Var Mod arity} {τ : Ty} :
    HasType Γ φ τ ↔ Nonempty (CanonDeriv Γ [] φ.toCanon τ) := by
  constructor
  · intro h
    induction h with
    | top Γ => exact ⟨by simpa using CanonDeriv.top (Γ := Γ) []⟩
    | bot Γ => exact ⟨by simpa using CanonDeriv.bot (Γ := Γ) []⟩
    | var Γ X τ _ =>
      exact ⟨by simpa using CanonDeriv.fvar (Γ := Γ.extend X τ) [] (Ctx.extend_apply_self Γ X τ)⟩
    | and _ _ ih₁ ih₂ =>
      obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
      exact ⟨by simpa using CanonDeriv.and d₁ d₂⟩
    | or _ _ ih₁ ih₂ =>
      obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
      exact ⟨by simpa using CanonDeriv.or d₁ d₂⟩
    | modal _ ih =>
      exact ⟨by simpa using CanonDeriv.modal fun i ↦ Classical.choice (ih i)⟩
    | abs hX _ ih =>
      obtain ⟨d⟩ := ih
      exact ⟨by simpa using CanonDeriv.abs (CanonDeriv.closeVar (Δ := []) hX d)⟩
    | app _ _ ih₁ ih₂ =>
      obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
      exact ⟨by simpa using CanonDeriv.app d₁ d₂⟩
    | mu hX _ ih =>
      obtain ⟨d⟩ := ih
      exact ⟨by simpa using CanonDeriv.mu (CanonDeriv.closeVar (Δ := []) hX d)⟩
    | nu hX _ ih =>
      obtain ⟨d⟩ := ih
      exact ⟨by simpa using CanonDeriv.nu (CanonDeriv.closeVar (Δ := []) hX d)⟩
  · intro h
    exact hasType_of_canonDeriv_aux φ.toCanon.depth le_rfl h

/-- Every well-typed formula has all free variables in the domain of its typing context. -/
theorem HasType.freeVars_subset_dom {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] {Γ : Ctx Var} {φ : Formula Var Mod arity} {τ : Ty}
    (h : HasType Γ φ τ) : φ.freeVars ⊆ Γ.dom := by
  obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp h
  rw [Formula.freeVars_eq_fvars]
  exact d.fvars_subset_dom

/-- A formula derivable in the empty context is automatically closed. -/
theorem HasType.isClosed_of_empty {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] {φ : Formula Var Mod arity} {τ : Ty}
    (h : HasType ∅ φ τ) : φ.IsClosed := by
  have hsub := h.freeVars_subset_dom
  rw [Ctx.dom_empty, Set.subset_empty_iff] at hsub
  exact (Formula.isClosed_iff φ).mpr hsub

/-- Unique Types (`main.tex:301`): if `Γ ⊢ φ : τ₁` and `Γ ⊢ φ : τ₂` are both derivable,
then `τ₁ = τ₂`. -/
theorem unique_types {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] {Γ : Ctx Var} {φ : Formula Var Mod arity} {τ₁ τ₂ : Ty}
    (h₁ : HasType Γ φ τ₁) (h₂ : HasType Γ φ τ₂) : τ₁ = τ₂ := by
  obtain ⟨d₁⟩ := hasType_iff_nonempty_canonDeriv.mp h₁
  obtain ⟨d₂⟩ := hasType_iff_nonempty_canonDeriv.mp h₂
  exact d₁.unique_type d₂

/-- Explicit derivation trees on raw named formulas (`defn_typing`, `main.tex:214-299`). -/
inductive RawTypeDeriv {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var] :
    Ctx Var → RawFormula Var Mod arity → Ty → Type max u v
  /-- Rule `⊤`. -/
  | top (Γ : Ctx Var) : RawTypeDeriv Γ .top .base
  /-- Rule `⊥`. -/
  | bot (Γ : Ctx Var) : RawTypeDeriv Γ .bot .base
  /-- Rule `var`. -/
  | var (Γ : Ctx Var) (X : Var) (τ : Ty) (hX : X ∉ Γ.dom) :
      RawTypeDeriv (Γ.extend X τ) (.var X) τ
  /-- Rule `∧`. -/
  | and {Γ : Ctx Var} {φ ψ : RawFormula Var Mod arity} :
      RawTypeDeriv Γ φ .base → RawTypeDeriv Γ ψ .base → RawTypeDeriv Γ (.and φ ψ) .base
  /-- Rule `∨`. -/
  | or {Γ : Ctx Var} {φ ψ : RawFormula Var Mod arity} :
      RawTypeDeriv Γ φ .base → RawTypeDeriv Γ ψ .base → RawTypeDeriv Γ (.or φ ψ) .base
  /-- Rule `♡`. -/
  | modal {Γ : Ctx Var} {m : Mod} {args : Fin (arity m) → RawFormula Var Mod arity} :
      (∀ i, RawTypeDeriv Γ (args i) .base) → RawTypeDeriv Γ (.modal m args) .base
  /-- Rule `λabs`. -/
  | abs {Γ : Ctx Var} {X : Var} {τ₁ τ₂ : Ty} {φ : RawFormula Var Mod arity} (hX : X ∉ Γ.dom) :
      RawTypeDeriv (Γ.extend X τ₁) φ τ₂ → RawTypeDeriv Γ (.abs X τ₁ φ) (.arrow τ₁ τ₂)
  /-- Rule `λapp`. -/
  | app {Γ : Ctx Var} {φ ψ : RawFormula Var Mod arity} {τ₁ τ₂ : Ty} :
      RawTypeDeriv Γ φ (.arrow τ₁ τ₂) → RawTypeDeriv Γ ψ τ₁ → RawTypeDeriv Γ (.app φ ψ) τ₂
  /-- Rule `μ`. -/
  | mu {Γ : Ctx Var} {X : Var} {τ : Ty} {φ : RawFormula Var Mod arity} (hX : X ∉ Γ.dom) :
      RawTypeDeriv (Γ.extend X τ) φ τ → RawTypeDeriv Γ (.mu X τ φ) τ
  /-- Rule `ν`. -/
  | nu {Γ : Ctx Var} {X : Var} {τ : Ty} {φ : RawFormula Var Mod arity} (hX : X ∉ Γ.dom) :
      RawTypeDeriv (Γ.extend X τ) φ τ → RawTypeDeriv Γ (.nu X τ φ) τ

/-- Quotient a raw derivation tree to its canonical $\alpha$-invariant derivation tree. -/
noncomputable def RawTypeDeriv.toCanonDeriv {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] {Γ : Ctx Var} {r : RawFormula Var Mod arity} {τ : Ty} :
    RawTypeDeriv Γ r τ → CanonDeriv Γ [] (r.toCanon []) τ
  | .top _ => by simpa using CanonDeriv.top (Γ := Γ) []
  | .bot _ => by simpa using CanonDeriv.bot (Γ := Γ) []
  | .var Γ X τ _ =>
    by simpa using CanonDeriv.fvar (Γ := Γ.extend X τ) [] (Ctx.extend_apply_self Γ X τ)
  | .and d₁ d₂ => by simpa using CanonDeriv.and d₁.toCanonDeriv d₂.toCanonDeriv
  | .or d₁ d₂ => by simpa using CanonDeriv.or d₁.toCanonDeriv d₂.toCanonDeriv
  | .modal ds => by simpa using CanonDeriv.modal fun i ↦ (ds i).toCanonDeriv
  | .abs hX d => by
    have h := CanonDeriv.abs (CanonDeriv.closeVar (Δ := []) hX d.toCanonDeriv)
    simpa [RawFormula.toCanon_singleton] using h
  | .app d₁ d₂ => by simpa using CanonDeriv.app d₁.toCanonDeriv d₂.toCanonDeriv
  | .mu hX d => by
    have h := CanonDeriv.mu (CanonDeriv.closeVar (Δ := []) hX d.toCanonDeriv)
    simpa [RawFormula.toCanon_singleton] using h
  | .nu hX d => by
    have h := CanonDeriv.nu (CanonDeriv.closeVar (Δ := []) hX d.toCanonDeriv)
    simpa [RawFormula.toCanon_singleton] using h

/-- Unique derivation up to $\alpha$-equivalence (`main.tex:301`): any two raw typing derivations
of $\alpha$-equivalent formulas `r₁, r₂` for `Γ ⊢ φ : τ` project to the exact same canonical
derivation tree. -/
theorem unique_derivation_up_to_alpha {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] {Γ : Ctx Var} {r₁ r₂ : RawFormula Var Mod arity} {τ : Ty}
    (hα : AlphaEquiv r₁ r₂) (d₁ : RawTypeDeriv Γ r₁ τ) (d₂ : RawTypeDeriv Γ r₂ τ) :
    HEq d₁.toCanonDeriv d₂.toCanonDeriv := by
  have haux : ∀ {c₁ c₂ : CanonFormula Var Mod arity} (_ : c₁ = c₂)
      (x : CanonDeriv Γ [] c₁ τ) (y : CanonDeriv Γ [] c₂ τ), HEq x y := by
    rintro c _ rfl x y
    exact heq_of_eq (Subsingleton.elim x y)
  exact haux (alphaEquiv_iff.mp hα) d₁.toCanonDeriv d₂.toCanonDeriv

/-! ### Order of a Closed Well-Typed Formula (`main.tex:303-320`) -/

/-- `ψ` is a closed subformula of `φ` when `ψ` is closed and `ψ.toCanon` occurs as a subterm
of `φ.toCanon`. -/
def Formula.IsClosedSubformula {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (ψ φ : Formula Var Mod arity) : Prop :=
  ψ.IsClosed ∧ ψ.toCanon ∈ φ.toCanon.subtermsList

/-- The set of type orders of all closed subformulas of `φ` (`main.tex:306`). -/
def Formula.closedSubformulaOrders {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] (φ : Formula Var Mod arity) : Set ℕ :=
  {n : ℕ | ∃ (ψ : Formula Var Mod arity) (τ : Ty),
    ψ.IsClosedSubformula φ ∧ HasType ∅ ψ τ ∧ τ.order = n}

theorem Formula.closedSubformulaOrders_finite {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] (φ : Formula Var Mod arity) :
    φ.closedSubformulaOrders.Finite := by
  classical
  let orderOfCanon (c : CanonFormula Var Mod arity) : ℕ :=
    if h : ∃ τ : Ty, Nonempty (CanonDeriv ∅ [] c τ) then (Classical.choose h).order else 0
  refine (φ.toCanon.subtermsList.map orderOfCanon).toFinset.finite_toSet.subset ?_
  intro n hn
  obtain ⟨ψ, τ, ⟨_, hmem⟩, hty, rfl⟩ := hn
  obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hty
  have hex : ∃ τ' : Ty, Nonempty (CanonDeriv ∅ [] ψ.toCanon τ') := ⟨τ, ⟨d⟩⟩
  have hchoose : Classical.choose hex = τ := by
    obtain ⟨d'⟩ := Classical.choose_spec hex
    exact d'.unique_type d
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  refine ⟨ψ.toCanon, hmem, ?_⟩
  simp only [orderOfCanon, hex, ↓reduceDIte, hchoose]

theorem Formula.closedSubformulaOrders_nonempty {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] [Infinite Var] {φ : Formula Var Mod arity} {τ : Ty}
    (h : HasType ∅ φ τ) : φ.closedSubformulaOrders.Nonempty :=
  ⟨τ.order, φ, τ, ⟨h.isClosed_of_empty, φ.toCanon.self_mem_subtermsList⟩, h, rfl⟩

/-- The order `ord(φ)` of a closed well-typed formula `φ` (`main.tex:303-308`), defined as
`max { ord(τ) | τ is the type of a closed subformula of φ }`. -/
noncomputable def Formula.order {Var : Type u} {Mod : Type v} {arity : Mod → ℕ} [DecidableEq Var]
    (φ : Formula Var Mod arity) : ℕ :=
  sSup φ.closedSubformulaOrders

theorem Formula.order_eq_of_bounds {Var : Type u} {Mod : Type v} {arity : Mod → ℕ}
    [DecidableEq Var] {φ : Formula Var Mod arity} {n : ℕ}
    (hmem : n ∈ φ.closedSubformulaOrders)
    (hub : ∀ m ∈ φ.closedSubformulaOrders, m ≤ n) :
    φ.order = n := by
  have hbdd : BddAbove φ.closedSubformulaOrders := ⟨n, hub⟩
  exact le_antisymm (csSup_le ⟨n, hmem⟩ hub) (le_csSup hbdd hmem)

/-! ### Formula-Order Examples (`main.tex:312-320`) -/

section OrderExamples

variable {Mod : Type v} {arity : Mod → ℕ} (m : Mod) (hm : arity m = 2)

private lemma hasType_closedSubformula_mem {Var : Type u} [DecidableEq Var] [Infinite Var]
    {φ ψ : Formula Var Mod arity} {τ : Ty}
    (hmem : ψ.toCanon ∈ φ.toCanon.subtermsList) (hty : HasType ∅ ψ τ) :
    τ.order ∈ φ.closedSubformulaOrders :=
  ⟨ψ, τ, ⟨hty.isClosed_of_empty, hmem⟩, hty, rfl⟩

/-- Example 1 (`main.tex:315`): `ord(μ X^•. (X ∧ ♡(⊤, X))) = 0` for a binary modality `♡`. -/
theorem order_example_one :
    let φ : Formula ℕ Mod arity :=
      Formula.mu 0 .base
        ((Formula.var 0).and
          (Formula.modal m (fun i ↦
            if (Fin.cast hm i).1 = 0 then Formula.top else Formula.var 0)))
    HasType ∅ φ .base ∧ φ.order = 0 := by
  intro φ
  have hty : HasType ∅ φ .base := by
    refine HasType.mu (by simp) (HasType.and (HasType.var ∅ 0 .base (by simp)) ?_)
    refine HasType.modal fun i ↦ ?_
    by_cases h0 : (Fin.cast hm i).1 = 0
    · simp only [h0, ↓reduceIte]; exact HasType.top _
    · simp only [h0, ↓reduceIte]; exact HasType.var ∅ 0 .base (by simp)
  refine ⟨hty, Formula.order_eq_of_bounds ?_ ?_⟩
  · simpa using hasType_closedSubformula_mem φ.toCanon.self_mem_subtermsList hty
  · rintro n ⟨ψ, τ, ⟨_, hsub⟩, hψ, rfl⟩
    obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hψ
    have hc : φ.toCanon = .mu .base (.and (.bvar 0)
        (.modal m (fun i ↦ if (Fin.cast hm i).1 = 0 then .top else .bvar 0))) := by
      simp only [φ, Formula.toCanon_mu, Formula.toCanon_and, Formula.toCanon_var,
        Formula.toCanon_modal, CanonFormula.closeVar_and, CanonFormula.closeVar_fvar,
        CanonFormula.closeVar_modal, ↓reduceIte]
      congr 3; funext i; by_cases h0 : i.1 = 0 <;> simp [h0]
    rw [hc] at hsub
    simp only [CanonFormula.subtermsList_mu, CanonFormula.subtermsList_and,
      CanonFormula.subtermsList_bvar, CanonFormula.subtermsList_modal, List.mem_cons,
      List.mem_append, List.mem_flatten, List.mem_ofFn, List.not_mem_nil, or_false] at hsub
    rcases hsub with h | h | h | h | ⟨l, ⟨i, rfl⟩, hi⟩
    · rw [h] at d; cases d; simp
    · rw [h] at d; cases d; simp
    · rw [h] at d; cases d with | bvar hb => simp at hb
    · rw [h] at d; cases d; simp
    · by_cases h0 : (Fin.cast hm i).1 = 0
      · simp only [h0, ↓reduceIte, CanonFormula.subtermsList_top, List.mem_singleton] at hi
        rw [hi] at d; cases d; simp
      · simp only [h0, ↓reduceIte, CanonFormula.subtermsList_bvar, List.mem_singleton] at hi
        rw [hi] at d; cases d with | bvar hb => simp at hb

/-- Example 2 (`main.tex:316`): `ord(μ X^{•→•}. λ Y^•. (X Y)) = 1`. -/
theorem order_example_two :
    let φ : Formula ℕ Mod arity :=
      Formula.mu 0 (.arrow .base .base)
        (Formula.abs 1 .base ((Formula.var 0).app (Formula.var 1)))
    HasType ∅ φ (.arrow .base .base) ∧ φ.order = 1 := by
  intro φ
  have hty : HasType ∅ φ (.arrow .base .base) := by
    refine HasType.mu (by simp) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
    refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) (HasType.var_of_eq (by simp))
  refine ⟨hty, Formula.order_eq_of_bounds ?_ ?_⟩
  · simpa using hasType_closedSubformula_mem φ.toCanon.self_mem_subtermsList hty
  · rintro n ⟨ψ, τ, ⟨_, hsub⟩, hψ, rfl⟩
    obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hψ
    have hc : φ.toCanon = .mu (.arrow .base .base) (.abs .base (.app (.bvar 1) (.bvar 0))) := by
      simp [φ]
    rw [hc] at hsub
    simp only [CanonFormula.subtermsList_mu, CanonFormula.subtermsList_abs,
      CanonFormula.subtermsList_app, CanonFormula.subtermsList_bvar, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hsub
    rcases hsub with h | h | h | h | h
    · rw [h] at d; cases d; simp
    · rw [h] at d
      cases d with
      | abs d₁ =>
        cases d₁ with
        | app d₂ _ => cases d₂ with | bvar hb => simp at hb
    · rw [h] at d
      cases d with
      | app d₁ _ => cases d₁ with | bvar hb => simp at hb
    · rw [h] at d; cases d with | bvar hb => simp at hb
    · rw [h] at d; cases d with | bvar hb => simp at hb

/-- Example 3 (`main.tex:317`): `ord(λ X^{•→•}. ⊥) = 2`. -/
theorem order_example_three :
    let φ : Formula ℕ Mod arity := Formula.abs 0 (.arrow .base .base) Formula.bot
    HasType ∅ φ (.arrow (.arrow .base .base) .base) ∧ φ.order = 2 := by
  intro φ
  have hty : HasType ∅ φ (.arrow (.arrow .base .base) .base) :=
    HasType.abs (by simp) (HasType.bot _)
  refine ⟨hty, Formula.order_eq_of_bounds ?_ ?_⟩
  · simpa using hasType_closedSubformula_mem φ.toCanon.self_mem_subtermsList hty
  · rintro n ⟨ψ, τ, ⟨_, hsub⟩, hψ, rfl⟩
    obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hψ
    have hc : φ.toCanon = .abs (.arrow .base .base) .bot := by
      simp [φ]
    rw [hc] at hsub
    simp only [CanonFormula.subtermsList_abs, CanonFormula.subtermsList_bot, List.mem_cons,
      List.not_mem_nil, or_false] at hsub
    rcases hsub with h | h
    · rw [h] at d
      cases d with
      | abs d₁ => cases d₁; simp
    · rw [h] at d; cases d; simp

/-- Example 4 (`main.tex:318`): `ord((λ X^{•→•}. ⊥)(λ Y^•. Y)) = 2`. -/
theorem order_example_four :
    let φ : Formula ℕ Mod arity :=
      (Formula.abs 0 (.arrow .base .base) Formula.bot).app
        (Formula.abs 1 .base (Formula.var 1))
    HasType ∅ φ .base ∧ φ.order = 2 := by
  intro φ
  have htyL : HasType ∅ (Formula.abs 0 (.arrow .base .base) Formula.bot : Formula ℕ Mod arity)
      (.arrow (.arrow .base .base) .base) :=
    HasType.abs (by simp) (HasType.bot _)
  have htyR : HasType ∅ (Formula.abs 1 .base (Formula.var 1) : Formula ℕ Mod arity)
      (.arrow .base .base) :=
    HasType.abs (by simp) (HasType.var ∅ 1 .base (by simp))
  have hty : HasType ∅ φ .base := HasType.app htyL htyR
  refine ⟨hty, Formula.order_eq_of_bounds ?_ ?_⟩
  · have hmem : (Formula.abs 0 (.arrow .base .base) Formula.bot : Formula ℕ Mod arity).toCanon ∈
        φ.toCanon.subtermsList := by simp [φ]
    simpa using hasType_closedSubformula_mem hmem htyL
  · rintro n ⟨ψ, τ, ⟨_, hsub⟩, hψ, rfl⟩
    obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hψ
    have hc : φ.toCanon = .app (.abs (.arrow .base .base) .bot) (.abs .base (.bvar 0)) := by
      simp [φ]
    rw [hc] at hsub
    simp only [CanonFormula.subtermsList_app, CanonFormula.subtermsList_abs,
      CanonFormula.subtermsList_bot, CanonFormula.subtermsList_bvar, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hsub
    rcases hsub with h | (h | h) | (h | h)
    · rw [h] at d
      cases d with
      | app d₁ _ =>
        cases d₁ with
        | abs d₂ => cases d₂; simp
    · rw [h] at d
      cases d with
      | abs d₁ => cases d₁; simp
    · rw [h] at d; cases d; simp
    · rw [h] at d
      cases d with
      | abs d₁ =>
        cases d₁ with
        | bvar hb =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb; simp
    · rw [h] at d; cases d with | bvar hb => simp at hb

end OrderExamples

end Papers.arxiv_2607_19160
