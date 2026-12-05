module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berardi, Ugo de' Liguoro, Daisuke
   Kimura, Daniel Osorio-Valencia, "An Infinitary Lambda Calculus with Global Trace Condition
   (Extended Abstract)", arXiv:2606.23573, https://arxiv.org/abs/2606.23573. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23573.Reduction
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup

/-!
# Coinductive Typing System and Global Trace Condition

This module formalizes the typing system of Section 2 of `arXiv:2606.23573`: typing contexts, the
8 coinductive typing rules of Figure 1 (`fig:WST-rulesTraces`), derivation trees with no infinite
`wk`-nesting (Definition 6), stationary/progressing traces and the Global Trace Condition
(Definition 7), and free-variable confinement (`Derivation.fv_subset_dom`).

## Main definitions

- `Ctx`: finite sequence of variable-type bindings with pairwise distinct variables.
- `PreDeriv`, `Derivation`, `Derivable`, `WTyped`: coinductive derivation trees (Definition 6).
- `TracePos`, `TraceColor`, `TraceStep`, `InfBranch`, `SatisfiesGTC`, `Proof`, `Provable`, `InGTC`:
  traces and the Global Trace Condition (Definition 7).

## Main results

- `PreDeriv.traceStep_preserves_typeAt`: every trace edge preserves the tracked type.
- `PreDeriv.var_mem_fv_of_infProgressing`: any variable tracked by an infinitely progressing trace
  occurs free in the subject term.
- `PreDeriv.stripWk`: every valid `NoInfWk` derivation strips down to a non-`wk` root.
- `Derivation.fv_subset_dom`: free variables of a derivable term lie in the context domain.
-/

namespace Papers.arxiv_2606_23573

public section

/-! ### Typing Contexts (Definition 6.1) -/

/-- A typing context is a finite list of `(Var × SimpleType)` bindings with pairwise distinct
variables (Definition 6.1). -/
@[ext]
structure Ctx where
  /-- Underlying list of variable-type declarations. -/
  bindings : List (Var × SimpleType)
  /-- Variables declared in the context are pairwise distinct. -/
  nodup : (bindings.map Prod.fst).Nodup

namespace Ctx

/-- The empty typing context. -/
def empty : Ctx := ⟨[], List.nodup_nil⟩

/-- Domain of a typing context as a finite set of variables. -/
def dom (Γ : Ctx) : Finset Var := (Γ.bindings.map Prod.fst).toFinset

/-- Lookup the type assigned to `x` in `Γ`. -/
def lookup (Γ : Ctx) (x : Var) : Option SimpleType := Γ.bindings.lookup x

/-- Context inclusion `Γ ⊆ Γ'` (Definition 6 / Figure 1): every binding of `Γ` occurs in `Γ'`
(allowing weakening and exchange). -/
abbrev Subset (Γ Γ' : Ctx) : Prop := ∀ p ∈ Γ.bindings, p ∈ Γ'.bindings

theorem subset_iff {Γ Γ' : Ctx} : Γ.Subset Γ' ↔ ∀ p ∈ Γ.bindings, p ∈ Γ'.bindings := by rfl

/-- Two contexts are compatible if they agree on all shared variables. -/
abbrev Compatible (Γ₁ Γ₂ : Ctx) : Prop :=
  ∀ x A₁ A₂, (x, A₁) ∈ Γ₁.bindings → (x, A₂) ∈ Γ₂.bindings → A₁ = A₂

theorem compatible_iff {Γ₁ Γ₂ : Ctx} :
    Γ₁.Compatible Γ₂ ↔ ∀ x A₁ A₂, (x, A₁) ∈ Γ₁.bindings → (x, A₂) ∈ Γ₂.bindings → A₁ = A₂ := by rfl

/-- Variable map `ρ : Var → Var` transports context `Γ` into context `Δ`. -/
abbrev MapsVia (ρ : Var → Var) (Γ Δ : Ctx) : Prop :=
  ∀ x A, (x, A) ∈ Γ.bindings → (ρ x, A) ∈ Δ.bindings

theorem mapsVia_iff {ρ : Var → Var} {Γ Δ : Ctx} :
    MapsVia ρ Γ Δ ↔ ∀ x A, (x, A) ∈ Γ.bindings → (ρ x, A) ∈ Δ.bindings := by rfl

@[simp]
theorem bindings_empty : empty.bindings = [] := by rfl

@[simp]
theorem dom_empty : empty.dom = ∅ := by simp [dom, empty]

theorem mem_dom_iff {Γ : Ctx} {x : Var} : x ∈ Γ.dom ↔ ∃ A, (x, A) ∈ Γ.bindings := by
  simp [dom]

theorem unique_type {Γ : Ctx} {x : Var} {A B : SimpleType}
    (hA : (x, A) ∈ Γ.bindings) (hB : (x, B) ∈ Γ.bindings) : A = B := by
  rcases Γ with ⟨bs, hnd⟩
  induction bs with
  | nil => simp at hA
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hA with hA' | hA' <;> rcases List.mem_cons.1 hB with hB' | hB'
    · rw [← hA'] at hB'; exact (Prod.mk.inj hB').2.symm
    · exfalso; apply hnd.1
      have h1 : p.1 = x := (congrArg Prod.fst hA').symm
      rw [h1]; exact List.mem_map.2 ⟨(x, B), hB', rfl⟩
    · exfalso; apply hnd.1
      have h1 : p.1 = x := (congrArg Prod.fst hB').symm
      rw [h1]; exact List.mem_map.2 ⟨(x, A), hA', rfl⟩
    · exact ih hnd.2 hA' hB'

theorem lookup_eq_some_iff {Γ : Ctx} {x : Var} {A : SimpleType} :
    Γ.lookup x = some A ↔ (x, A) ∈ Γ.bindings := by
  unfold lookup
  rcases Γ with ⟨bs, hnd⟩
  induction bs with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases p with ⟨y, B⟩
    simp only [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, Option.some.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (rfl | hmem)
        · rfl
        · exfalso; exact hnd.1 (List.mem_map.2 ⟨(x, A), hmem, rfl⟩)
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, hxy, false_and, false_or]
      exact ih hnd.2

theorem subset_refl (Γ : Ctx) : Γ.Subset Γ := fun _ h => h

theorem subset_trans {Γ₁ Γ₂ Γ₃ : Ctx} (h₁ : Γ₁.Subset Γ₂) (h₂ : Γ₂.Subset Γ₃) :
    Γ₁.Subset Γ₃ := fun p hp => h₂ p (h₁ p hp)

theorem dom_subset_of_subset {Γ Γ' : Ctx} (h : Γ.Subset Γ') : Γ.dom ⊆ Γ'.dom := by
  intro x hx
  obtain ⟨A, hA⟩ := mem_dom_iff.1 hx
  exact mem_dom_iff.2 ⟨A, h _ hA⟩

theorem empty_subset (Γ : Ctx) : empty.Subset Γ := fun _ h => nomatch h

theorem compatible_refl (Γ : Ctx) : Γ.Compatible Γ :=
  fun _ _ _ h₁ h₂ => unique_type h₁ h₂

theorem compatible_symm {Γ₁ Γ₂ : Ctx} (h : Γ₁.Compatible Γ₂) : Γ₂.Compatible Γ₁ :=
  fun x A₁ A₂ h₁ h₂ => (h x A₂ A₁ h₂ h₁).symm

theorem compatible_of_subset {Γ₁ Γ₂ Γ : Ctx} (h₁ : Γ₁.Subset Γ) (h₂ : Γ₂.Subset Γ) :
    Γ₁.Compatible Γ₂ :=
  fun _ _ _ ha hb => unique_type (h₁ _ ha) (h₂ _ hb)

theorem compatible_sub_left {Γ₁ Γ₁' Γ₂ : Ctx} (hsub : Γ₁.Subset Γ₁') (h : Γ₁'.Compatible Γ₂) :
    Γ₁.Compatible Γ₂ :=
  fun x A₁ A₂ ha hb => h x A₁ A₂ (hsub _ ha) hb

theorem compatible_sub_right {Γ₁ Γ₂ Γ₂' : Ctx} (hsub : Γ₂.Subset Γ₂') (h : Γ₁.Compatible Γ₂') :
    Γ₁.Compatible Γ₂ :=
  fun x A₁ A₂ ha hb => h x A₁ A₂ ha (hsub _ hb)

/-- Prepend a fresh variable declaration `(x, A)` to `Γ`. -/
def cons (x : Var) (A : SimpleType) (Γ : Ctx) (hx : x ∉ Γ.dom) : Ctx where
  bindings := (x, A) :: Γ.bindings
  nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => hx ?_, Γ.nodup⟩
    exact List.mem_toFinset.2 hmem

@[simp]
theorem bindings_cons (x : Var) (A : SimpleType) (Γ : Ctx) (hx : x ∉ Γ.dom) :
    (Γ.cons x A hx).bindings = (x, A) :: Γ.bindings := by rfl

@[simp]
theorem dom_cons (x : Var) (A : SimpleType) (Γ : Ctx) (hx : x ∉ Γ.dom) :
    (Γ.cons x A hx).dom = insert x Γ.dom := by
  ext y; simp [dom, cons]

theorem subset_cons (x : Var) (A : SimpleType) (Γ : Ctx) (hx : x ∉ Γ.dom) :
    Γ.Subset (Γ.cons x A hx) :=
  fun _ hp => List.mem_cons_of_mem _ hp

theorem subset_cons_of_subset {x : Var} {A : SimpleType} {Γ Γ' : Ctx}
    (h : Γ.Subset Γ') (hx : x ∉ Γ.dom) (hx' : x ∉ Γ'.dom) :
    (Γ.cons x A hx).Subset (Γ'.cons x A hx') := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h p hp')

theorem compatible_cons {x : Var} {A : SimpleType} {Γ₁ Γ₂ : Ctx}
    (h : Γ₁.Compatible Γ₂) (hx₁ : x ∉ Γ₁.dom) (hx₂ : x ∉ Γ₂.dom) :
    (Γ₁.cons x A hx₁).Compatible (Γ₂.cons x A hx₂) := by
  intro y B₁ B₂ h₁ h₂
  rcases List.mem_cons.1 h₁ with h₁' | h₁' <;> rcases List.mem_cons.1 h₂ with h₂' | h₂'
  · exact (Prod.mk.inj h₁').2.trans (Prod.mk.inj h₂').2.symm
  · exfalso; exact hx₂ (mem_dom_iff.2 ⟨B₂, (Prod.mk.inj h₁').1 ▸ h₂'⟩)
  · exfalso; exact hx₁ (mem_dom_iff.2 ⟨B₁, (Prod.mk.inj h₂').1 ▸ h₁'⟩)
  · exact h y B₁ B₂ h₁' h₂'

/-- Filter a context by a predicate on variables. -/
def filter (Γ : Ctx) (P : Var → Bool) : Ctx where
  bindings := Γ.bindings.filter (fun p => P p.1)
  nodup := Γ.nodup.sublist (List.filter_sublist.map Prod.fst)

@[simp]
theorem mem_filter_iff {Γ : Ctx} {P : Var → Bool} {p : Var × SimpleType} :
    p ∈ (Γ.filter P).bindings ↔ p ∈ Γ.bindings ∧ P p.1 = true := by
  simp [filter]

theorem filter_subset (Γ : Ctx) (P : Var → Bool) : (Γ.filter P).Subset Γ :=
  fun _ hp => (mem_filter_iff.1 hp).1

/-- Remove any binding for variable `x` from `Γ`. -/
def erase (Γ : Ctx) (x : Var) : Ctx := Γ.filter (fun y => decide (y ≠ x))

@[simp]
theorem mem_erase_iff {Γ : Ctx} {x : Var} {p : Var × SimpleType} :
    p ∈ (Γ.erase x).bindings ↔ p ∈ Γ.bindings ∧ p.1 ≠ x := by
  simp [erase]

theorem not_mem_dom_erase (Γ : Ctx) (x : Var) : x ∉ (Γ.erase x).dom := by
  intro hx
  obtain ⟨A, hA⟩ := mem_dom_iff.1 hx
  exact (mem_erase_iff.1 hA).2 rfl

/-- Restrict a context `Γ` to variables lying in `S : Set Var`. -/
noncomputable def restrict (Γ : Ctx) (S : Set Var) : Ctx := by
  classical
  exact Γ.filter (fun x => decide (x ∈ S))

theorem mem_restrict_iff {Γ : Ctx} {S : Set Var} {p : Var × SimpleType} :
    p ∈ (Γ.restrict S).bindings ↔ p ∈ Γ.bindings ∧ p.1 ∈ S := by
  classical
  simp [restrict]

theorem restrict_subset (Γ : Ctx) (S : Set Var) : (Γ.restrict S).Subset Γ :=
  fun _ hp => (mem_restrict_iff.1 hp).1

theorem restrict_subset_restrict {Γ₁ Γ₂ : Ctx} {S₁ S₂ : Set Var}
    (hΓ : Γ₁.Subset Γ₂) (hS : S₁ ⊆ S₂) : (Γ₁.restrict S₁).Subset (Γ₂.restrict S₂) :=
  fun _ hp => by
    rcases mem_restrict_iff.1 hp with ⟨h1, h2⟩
    exact mem_restrict_iff.2 ⟨hΓ _ h1, hS h2⟩

theorem restrict_empty (Γ : Ctx) : Γ.restrict ∅ = empty := by
  apply Ctx.ext
  cases h : (Γ.restrict ∅).bindings with
  | nil => rfl
  | cons p ps =>
    have hp : p ∈ (Γ.restrict ∅).bindings := by rw [h]; exact List.mem_cons_self
    exact ((mem_restrict_iff.1 hp).2).elim

theorem restrict_cons_subset (Γ : Ctx) (x : Var) (A : SimpleType) (hx : x ∉ Γ.dom)
    (S : Set Var) :
    ((Γ.cons x A hx).restrict S).Subset
      ((Γ.restrict (S \ {x})).cons x A (by
        intro hm
        obtain ⟨B, hB⟩ := mem_dom_iff.1 hm
        exact hx (mem_dom_iff.2 ⟨B, (mem_restrict_iff.1 hB).1⟩))) := by
  intro p hp
  rcases mem_restrict_iff.1 hp with ⟨hp1, hp2⟩
  rcases List.mem_cons.1 hp1 with rfl | hp'
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    have hne : p.1 ≠ x := fun heq => hx (mem_dom_iff.2 ⟨p.2, heq ▸ hp'⟩)
    exact mem_restrict_iff.2 ⟨hp', ⟨hp2, hne⟩⟩

/-- Merge two compatible contexts into a single context containing both. -/
def union (Γ₁ Γ₂ : Ctx) (_ : Γ₁.Compatible Γ₂) : Ctx where
  bindings := Γ₁.bindings ++ Γ₂.bindings.filter (fun p => decide (p.1 ∉ Γ₁.dom))
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨Γ₁.nodup, ?_, ?_⟩
    · exact Γ₂.nodup.sublist (List.filter_sublist.map Prod.fst)
    · intro x hx₁ y hy₂ hxy
      subst hxy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy₂
      rw [List.mem_filter, decide_eq_true_eq] at hp
      exact hp.2 (List.mem_toFinset.2 hx₁)

theorem subset_union_left (Γ₁ Γ₂ : Ctx) (h : Γ₁.Compatible Γ₂) :
    Γ₁.Subset (Γ₁.union Γ₂ h) :=
  fun _ hp => List.mem_append_left _ hp

theorem subset_union_right (Γ₁ Γ₂ : Ctx) (h : Γ₁.Compatible Γ₂) :
    Γ₂.Subset (Γ₁.union Γ₂ h) := by
  rintro ⟨x, A⟩ hp
  by_cases hx : x ∈ Γ₁.dom
  · obtain ⟨B, hB⟩ := mem_dom_iff.1 hx
    have hAB : B = A := h x B A hB hp
    subst hAB
    exact List.mem_append_left _ hB
  · exact List.mem_append_right _ (List.mem_filter.2 ⟨hp, decide_eq_true hx⟩)

theorem mem_union_iff {Γ₁ Γ₂ : Ctx} {h : Γ₁.Compatible Γ₂} {p : Var × SimpleType} :
    p ∈ (Γ₁.union Γ₂ h).bindings ↔ p ∈ Γ₁.bindings ∨ p ∈ Γ₂.bindings := by
  constructor
  · intro hp
    rcases List.mem_append.1 hp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_filter.1 h2).1
  · rintro (h1 | h2)
    · exact subset_union_left Γ₁ Γ₂ h p h1
    · exact subset_union_right Γ₁ Γ₂ h p h2

theorem mapsVia_id_of_subset {Γ Δ : Ctx} (h : Γ.Subset Δ) : MapsVia id Γ Δ :=
  fun _ _ hp => h _ hp

theorem mapsVia_trans_subset {ρ : Var → Var} {Γ Δ₁ Δ₂ : Ctx}
    (h₁ : MapsVia ρ Γ Δ₁) (h₂ : Δ₁.Subset Δ₂) : MapsVia ρ Γ Δ₂ :=
  fun x A hp => h₂ _ (h₁ x A hp)

theorem mapsVia_of_subset_left {ρ : Var → Var} {Γ₁ Γ₂ Δ : Ctx}
    (h₁ : Γ₁.Subset Γ₂) (h₂ : MapsVia ρ Γ₂ Δ) : MapsVia ρ Γ₁ Δ :=
  fun x A hp => h₂ x A (h₁ _ hp)

theorem mapsVia_cons {ρ : Var → Var} {Γ Δ : Ctx} {x z : Var} {A : SimpleType}
    (h : MapsVia ρ Γ Δ) (hx : x ∉ Γ.dom) (hz : z ∉ Δ.dom) :
    MapsVia (Function.update ρ x z) (Γ.cons x A hx) (Δ.cons z A hz) := by
  intro y B hy
  rcases List.mem_cons.1 hy with hEq | hy'
  · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    simp [cons]
  · have hyx : y ≠ x := fun heq => hx (mem_dom_iff.2 ⟨B, heq ▸ hy'⟩)
    rw [Function.update_of_ne hyx]
    exact List.mem_cons_of_mem _ (h y B hy')

end Ctx

/-! ### Coinductive Derivation Trees (Figure 1 & Definition 6) -/

/-- Head constructors for coinductive derivation trees corresponding 1:1 to the 8 rules of
Figure 1 (`fig:WST-rulesTraces`). -/
inductive DerivHead : Type where
  /-- Weakening + exchange (`wk`): `Γ ⊢ t : A` from `Γ₀ ⊢ t : A` with `Γ₀ ⊆ Γ`. -/
  | wk : Ctx → Term → SimpleType → DerivHead
  /-- Variable (`var`): `Γ ⊢ var x : A` with `(x, A) ∈ Γ`. -/
  | var : Ctx → Var → SimpleType → DerivHead
  /-- Abstraction (`λ`): `Γ ⊢ λ x:A. body : A → B` from `Γ, x:A ⊢ body : B`. -/
  | abs : Ctx → Var → SimpleType → SimpleType → Term → DerivHead
  /-- Variable application (`ap_v`): `Γ ⊢ t (var x) : B` from `Γ ⊢ t : A → B` with `(x, A) ∈ Γ`. -/
  | apVar : Ctx → Term → Var → SimpleType → SimpleType → DerivHead
  /-- Non-variable application (`ap_{¬v}`): `Γ ⊢ t s : C` from `Γ ⊢ t : B → C` and `Γ ⊢ s : B`. -/
  | apNotVar : Ctx → Term → Term → SimpleType → SimpleType → DerivHead
  /-- Numeral zero (`0`): `Γ ⊢ 0 : N`. -/
  | zero : Ctx → DerivHead
  /-- Successor (`succ`): `Γ ⊢ succ(t) : N` from `Γ ⊢ t : N`. -/
  | succ : Ctx → Term → DerivHead
  /-- Conditional (`cond`): `Γ ⊢ cond(t, s) : N → B` from `Γ ⊢ t : B` and `Γ ⊢ s : N → B`. -/
  | cond : Ctx → Term → Term → SimpleType → DerivHead

/-- Arity of each typing rule in Figure 1. -/
@[expose] def DerivHead.Arity : DerivHead → Type
  | .wk _ _ _ => Unit
  | .var _ _ _ => PEmpty
  | .abs _ _ _ _ _ => Unit
  | .apVar _ _ _ _ _ => Unit
  | .apNotVar _ _ _ _ _ => Bool
  | .zero _ => PEmpty
  | .succ _ _ => Unit
  | .cond _ _ _ _ => Bool

/-- Polynomial functor defining coinductive pre-derivations. -/
@[expose] def derivPF : PFunctor.{0, 0} :=
  ⟨DerivHead, DerivHead.Arity⟩

/-- Coinductive pre-derivation trees over the 8 rules of Figure 1. -/
@[ext]
structure PreDeriv where
  /-- Underlying element of `PFunctor.M derivPF`. -/
  toM : PFunctor.M derivPF

/-- One-step coalgebraic view of a `PreDeriv` node. -/
inductive DerivView (α : Type) : Type where
  | wk : Ctx → Term → SimpleType → α → DerivView α
  | var : Ctx → Var → SimpleType → DerivView α
  | abs : Ctx → Var → SimpleType → SimpleType → Term → α → DerivView α
  | apVar : Ctx → Term → Var → SimpleType → SimpleType → α → DerivView α
  | apNotVar : Ctx → Term → Term → SimpleType → SimpleType → α → α → DerivView α
  | zero : Ctx → DerivView α
  | succ : Ctx → Term → α → DerivView α
  | cond : Ctx → Term → Term → SimpleType → α → α → DerivView α

namespace PreDeriv

private def ofDerivView {α : Type} : DerivView α → derivPF.Obj α
  | .wk Γ t A sub => ⟨.wk Γ t A, fun _ => sub⟩
  | .var Γ x A => ⟨.var Γ x A, PEmpty.elim⟩
  | .abs Γ x A B body sub => ⟨.abs Γ x A B body, fun _ => sub⟩
  | .apVar Γ t x A B sub => ⟨.apVar Γ t x A B, fun _ => sub⟩
  | .apNotVar Γ t s B C subL subR => ⟨.apNotVar Γ t s B C, fun b => bif b then subR else subL⟩
  | .zero Γ => ⟨.zero Γ, PEmpty.elim⟩
  | .succ Γ t sub => ⟨.succ Γ t, fun _ => sub⟩
  | .cond Γ t s B subL subR => ⟨.cond Γ t s B, fun b => bif b then subR else subL⟩

private def toDerivView {α : Type} : derivPF.Obj α → DerivView α
  | ⟨.wk Γ t A, f⟩ => .wk Γ t A (f ())
  | ⟨.var Γ x A, _⟩ => .var Γ x A
  | ⟨.abs Γ x A B body, f⟩ => .abs Γ x A B body (f ())
  | ⟨.apVar Γ t x A B, f⟩ => .apVar Γ t x A B (f ())
  | ⟨.apNotVar Γ t s B C, f⟩ => .apNotVar Γ t s B C (f false) (f true)
  | ⟨.zero Γ, _⟩ => .zero Γ
  | ⟨.succ Γ t, f⟩ => .succ Γ t (f ())
  | ⟨.cond Γ t s B, f⟩ => .cond Γ t s B (f false) (f true)

/-- Corecursor producing a `PreDeriv` from a coalgebra `f : α → DerivView α`. -/
def corec {α : Type} (f : α → DerivView α) (a : α) : PreDeriv :=
  ⟨PFunctor.M.corec (F := derivPF) (fun x => ofDerivView (f x)) a⟩

/-- Destruct one rule layer of a `PreDeriv`. -/
def destView (d : PreDeriv) : DerivView PreDeriv :=
  match PFunctor.M.dest d.toM with
  | ⟨.wk Γ t A, f⟩ => .wk Γ t A ⟨f ()⟩
  | ⟨.var Γ x A, _⟩ => .var Γ x A
  | ⟨.abs Γ x A B body, f⟩ => .abs Γ x A B body ⟨f ()⟩
  | ⟨.apVar Γ t x A B, f⟩ => .apVar Γ t x A B ⟨f ()⟩
  | ⟨.apNotVar Γ t s B C, f⟩ => .apNotVar Γ t s B C ⟨f false⟩ ⟨f true⟩
  | ⟨.zero Γ, _⟩ => .zero Γ
  | ⟨.succ Γ t, f⟩ => .succ Γ t ⟨f ()⟩
  | ⟨.cond Γ t s B, f⟩ => .cond Γ t s B ⟨f false⟩ ⟨f true⟩

/-- Weakening/exchange constructor for `PreDeriv`. -/
def wk (Γ : Ctx) (t : Term) (A : SimpleType) (sub : PreDeriv) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.wk Γ t A, fun _ => sub.toM⟩⟩

/-- Variable axiom constructor for `PreDeriv`. -/
def var (Γ : Ctx) (x : Var) (A : SimpleType) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.var Γ x A, PEmpty.elim⟩⟩

/-- Abstraction constructor for `PreDeriv`. -/
def abs (Γ : Ctx) (x : Var) (A B : SimpleType) (body : Term) (sub : PreDeriv) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.abs Γ x A B body, fun _ => sub.toM⟩⟩

/-- Variable-argument application constructor `ap_v` for `PreDeriv`. -/
def apVar (Γ : Ctx) (t : Term) (x : Var) (A B : SimpleType) (sub : PreDeriv) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.apVar Γ t x A B, fun _ => sub.toM⟩⟩

/-- Non-variable-argument application constructor `ap_{¬v}` for `PreDeriv`. -/
def apNotVar (Γ : Ctx) (t s : Term) (B C : SimpleType) (subL subR : PreDeriv) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.apNotVar Γ t s B C, fun b => bif b then subR.toM else subL.toM⟩⟩

/-- Zero axiom constructor for `PreDeriv`. -/
def zero (Γ : Ctx) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.zero Γ, PEmpty.elim⟩⟩

/-- Successor constructor for `PreDeriv`. -/
def succ (Γ : Ctx) (t : Term) (sub : PreDeriv) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.succ Γ t, fun _ => sub.toM⟩⟩

/-- Conditional constructor for `PreDeriv`. -/
def cond (Γ : Ctx) (t s : Term) (B : SimpleType) (subL subR : PreDeriv) : PreDeriv :=
  ⟨PFunctor.M.mk ⟨.cond Γ t s B, fun b => bif b then subR.toM else subL.toM⟩⟩

@[simp]
theorem destView_wk (Γ : Ctx) (t : Term) (A : SimpleType) (sub : PreDeriv) :
    (wk Γ t A sub).destView = .wk Γ t A sub := by
  simp [wk, destView, PFunctor.M.dest_mk]

@[simp]
theorem destView_var (Γ : Ctx) (x : Var) (A : SimpleType) :
    (var Γ x A).destView = .var Γ x A := by
  simp [var, destView, PFunctor.M.dest_mk]

@[simp]
theorem destView_abs (Γ : Ctx) (x : Var) (A B : SimpleType) (body : Term) (sub : PreDeriv) :
    (abs Γ x A B body sub).destView = .abs Γ x A B body sub := by
  simp [abs, destView, PFunctor.M.dest_mk]

@[simp]
theorem destView_apVar (Γ : Ctx) (t : Term) (x : Var) (A B : SimpleType) (sub : PreDeriv) :
    (apVar Γ t x A B sub).destView = .apVar Γ t x A B sub := by
  simp [apVar, destView, PFunctor.M.dest_mk]

@[simp]
theorem destView_apNotVar (Γ : Ctx) (t s : Term) (B C : SimpleType) (subL subR : PreDeriv) :
    (apNotVar Γ t s B C subL subR).destView = .apNotVar Γ t s B C subL subR := by
  simp [apNotVar, destView, PFunctor.M.dest_mk]

@[simp]
theorem destView_zero (Γ : Ctx) : (zero Γ).destView = .zero Γ := by
  simp [zero, destView, PFunctor.M.dest_mk]

@[simp]
theorem destView_succ (Γ : Ctx) (t : Term) (sub : PreDeriv) :
    (succ Γ t sub).destView = .succ Γ t sub := by
  simp [succ, destView, PFunctor.M.dest_mk]

@[simp]
theorem destView_cond (Γ : Ctx) (t s : Term) (B : SimpleType) (subL subR : PreDeriv) :
    (cond Γ t s B subL subR).destView = .cond Γ t s B subL subR := by
  simp [cond, destView, PFunctor.M.dest_mk]

/-- Unfolding `destView` on `corec`. -/
theorem destView_corec {α : Type} (f : α → DerivView α) (a : α) :
    (corec f a).destView =
      match f a with
      | .wk Γ t A s => .wk Γ t A (corec f s)
      | .var Γ x A => .var Γ x A
      | .abs Γ x A B body s => .abs Γ x A B body (corec f s)
      | .apVar Γ t x A B s => .apVar Γ t x A B (corec f s)
      | .apNotVar Γ t s B C sL sR => .apNotVar Γ t s B C (corec f sL) (corec f sR)
      | .zero Γ => .zero Γ
      | .succ Γ t s => .succ Γ t (corec f s)
      | .cond Γ t s B sL sR => .cond Γ t s B (corec f sL) (corec f sR) := by
  unfold destView corec
  rw [PFunctor.M.dest_corec]
  cases f a <;> rfl

/-- Context at the root judgment of `d`. -/
def ctx (d : PreDeriv) : Ctx :=
  match d.destView with
  | .wk Γ _ _ _ => Γ
  | .var Γ _ _ => Γ
  | .abs Γ _ _ _ _ _ => Γ
  | .apVar Γ _ _ _ _ _ => Γ
  | .apNotVar Γ _ _ _ _ _ _ => Γ
  | .zero Γ => Γ
  | .succ Γ _ _ => Γ
  | .cond Γ _ _ _ _ _ => Γ

/-- Subject term at the root judgment of `d`. -/
def term (d : PreDeriv) : Term :=
  match d.destView with
  | .wk _ t _ _ => t
  | .var _ x _ => Term.var x
  | .abs _ x A _ body _ => Term.abs x A body
  | .apVar _ t x _ _ _ => Term.app t (Term.var x)
  | .apNotVar _ t s _ _ _ _ => Term.app t s
  | .zero _ => Term.zero
  | .succ _ t _ => Term.succ t
  | .cond _ t s _ _ _ => Term.cond t s

/-- Derived type at the root judgment of `d`. -/
def ty (d : PreDeriv) : SimpleType :=
  match d.destView with
  | .wk _ _ A _ => A
  | .var _ _ A => A
  | .abs _ _ A B _ _ => .arrow A B
  | .apVar _ _ _ _ B _ => B
  | .apNotVar _ _ _ _ C _ _ => C
  | .zero _ => .nat
  | .succ _ _ _ => .nat
  | .cond _ _ _ B _ _ => .arrow .nat B

@[simp] theorem ctx_wk (Γ t A sub) : (wk Γ t A sub).ctx = Γ := by simp [ctx]
@[simp] theorem ctx_var (Γ x A) : (var Γ x A).ctx = Γ := by simp [ctx]
@[simp] theorem ctx_abs (Γ x A B b sub) : (abs Γ x A B b sub).ctx = Γ := by simp [ctx]
@[simp] theorem ctx_apVar (Γ t x A B sub) : (apVar Γ t x A B sub).ctx = Γ := by simp [ctx]
@[simp] theorem ctx_apNotVar (Γ t s B C l r) : (apNotVar Γ t s B C l r).ctx = Γ := by simp [ctx]
@[simp] theorem ctx_zero (Γ) : (zero Γ).ctx = Γ := by simp [ctx]
@[simp] theorem ctx_succ (Γ t sub) : (succ Γ t sub).ctx = Γ := by simp [ctx]
@[simp] theorem ctx_cond (Γ t s B l r) : (cond Γ t s B l r).ctx = Γ := by simp [ctx]

@[simp] theorem term_wk (Γ t A sub) : (wk Γ t A sub).term = t := by simp [term]
@[simp] theorem term_var (Γ x A) : (var Γ x A).term = Term.var x := by simp [term]
@[simp] theorem term_abs (Γ x A B b sub) :
    (abs Γ x A B b sub).term = Term.abs x A b := by simp [term]
@[simp] theorem term_apVar (Γ t x A B sub) :
    (apVar Γ t x A B sub).term = Term.app t (Term.var x) := by simp [term]
@[simp] theorem term_apNotVar (Γ t s B C l r) :
    (apNotVar Γ t s B C l r).term = Term.app t s := by simp [term]
@[simp] theorem term_zero (Γ) : (zero Γ).term = Term.zero := by simp [term]
@[simp] theorem term_succ (Γ t sub) : (succ Γ t sub).term = Term.succ t := by simp [term]
@[simp] theorem term_cond (Γ t s B l r) :
    (cond Γ t s B l r).term = Term.cond t s := by simp [term]

@[simp] theorem ty_wk (Γ t A sub) : (wk Γ t A sub).ty = A := by simp [ty]
@[simp] theorem ty_var (Γ x A) : (var Γ x A).ty = A := by simp [ty]
@[simp] theorem ty_abs (Γ x A B b sub) : (abs Γ x A B b sub).ty = .arrow A B := by simp [ty]
@[simp] theorem ty_apVar (Γ t x A B sub) : (apVar Γ t x A B sub).ty = B := by simp [ty]
@[simp] theorem ty_apNotVar (Γ t s B C l r) : (apNotVar Γ t s B C l r).ty = C := by simp [ty]
@[simp] theorem ty_zero (Γ) : (zero Γ).ty = .nat := by simp [ty]
@[simp] theorem ty_succ (Γ t sub) : (succ Γ t sub).ty = .nat := by simp [ty]
@[simp] theorem ty_cond (Γ t s B l r) : (cond Γ t s B l r).ty = .arrow .nat B := by simp [ty]

/-- Premise child relation `Child d dir d'` (`dir = false` for unary/left, `dir = true` for
right premise of `apNotVar` or `cond`). -/
def Child (d : PreDeriv) (dir : Bool) (d' : PreDeriv) : Prop :=
  match d.destView with
  | .wk _ _ _ sub => dir = false ∧ d' = sub
  | .var _ _ _ => False
  | .abs _ _ _ _ _ sub => dir = false ∧ d' = sub
  | .apVar _ _ _ _ _ sub => dir = false ∧ d' = sub
  | .apNotVar _ _ _ _ _ subL subR => (dir = false ∧ d' = subL) ∨ (dir = true ∧ d' = subR)
  | .zero _ => False
  | .succ _ _ sub => dir = false ∧ d' = sub
  | .cond _ _ _ _ subL subR => (dir = false ∧ d' = subL) ∨ (dir = true ∧ d' = subR)

/-- Reflexive-transitive reachability of subderivations inside `d`. -/
abbrev Reachable (d d' : PreDeriv) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ dir, a.Child dir b) d d'

theorem reachable_refl (d : PreDeriv) : d.Reachable d :=
  Relation.ReflTransGen.refl

theorem reachable_child {d d' : PreDeriv} {dir : Bool} (h : d.Child dir d') : d.Reachable d' :=
  Relation.ReflTransGen.single ⟨dir, h⟩

theorem reachable_trans {a b c : PreDeriv} (h₁ : a.Reachable b) (h₂ : b.Reachable c) :
    a.Reachable c :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Local rule validity at the root of `d` according to Figure 1 (`fig:WST-rulesTraces`). -/
def ValidRoot (d : PreDeriv) : Prop :=
  match d.destView with
  | .wk Γ t A sub => sub.ctx.Subset Γ ∧ sub.term = t ∧ sub.ty = A
  | .var Γ x A => (x, A) ∈ Γ.bindings
  | .abs Γ x A B body sub =>
      ∃ hx : x ∉ Γ.dom, sub.ctx = Γ.cons x A hx ∧ sub.term = body ∧ sub.ty = B
  | .apVar Γ t x A B sub =>
      (x, A) ∈ Γ.bindings ∧ sub.ctx = Γ ∧ sub.term = t ∧ sub.ty = .arrow A B
  | .apNotVar Γ t s B C subL subR =>
      ¬ s.isVar ∧ subL.ctx = Γ ∧ subL.term = t ∧ subL.ty = .arrow B C ∧
      subR.ctx = Γ ∧ subR.term = s ∧ subR.ty = B
  | .zero _ => True
  | .succ Γ t sub => sub.ctx = Γ ∧ sub.term = t ∧ sub.ty = .nat
  | .cond Γ t s B subL subR =>
      subL.ctx = Γ ∧ subL.term = t ∧ subL.ty = B ∧
      subR.ctx = Γ ∧ subR.term = s ∧ subR.ty = .arrow .nat B

/-- Every reachable node in `d` is a valid instance of a Figure 1 typing rule. -/
abbrev Valid (d : PreDeriv) : Prop := ∀ d', d.Reachable d' → d'.ValidRoot

theorem Valid.root {d : PreDeriv} (h : d.Valid) : d.ValidRoot :=
  h d (reachable_refl d)

theorem Valid.child {d d' : PreDeriv} {dir : Bool} (hd : d.Valid) (hc : d.Child dir d') :
    d'.Valid :=
  fun d'' hreach => hd d'' (reachable_trans (reachable_child hc) hreach)

/-- One-step `wk` transition `d →_wk d'`. -/
abbrev WkStep (d d' : PreDeriv) : Prop :=
  ∃ Γ t A, d.destView = .wk Γ t A d'

/-- No node reachable from `d` initiates an infinite chain of consecutive `wk` rules
(Definition 6.2). -/
abbrev NoInfWk (d : PreDeriv) : Prop :=
  ∀ d', d.Reachable d' → Acc (fun y x => x.WkStep y) d'

theorem NoInfWk.root {d : PreDeriv} (h : d.NoInfWk) : Acc (fun y x => x.WkStep y) d :=
  h d (reachable_refl d)

theorem NoInfWk.child {d d' : PreDeriv} {dir : Bool} (hd : d.NoInfWk) (hc : d.Child dir d') :
    d'.NoInfWk :=
  fun d'' hreach => hd d'' (reachable_trans (reachable_child hc) hreach)

/-- Helper to establish `Valid` for a `corec` tree via a state invariant. -/
theorem valid_corec {α : Type} (f : α → DerivView α) (I : α → Prop)
    (hstep : ∀ a, I a →
      (corec f a).ValidRoot ∧
      match f a with
      | .wk _ _ _ s => I s
      | .var _ _ _ => True
      | .abs _ _ _ _ _ s => I s
      | .apVar _ _ _ _ _ s => I s
      | .apNotVar _ _ _ _ _ sL sR => I sL ∧ I sR
      | .zero _ => True
      | .succ _ _ s => I s
      | .cond _ _ _ _ sL sR => I sL ∧ I sR)
    {a : α} (ha : I a) : (corec f a).Valid := by
  intro d' hreach
  suffices hinv : ∃ b, I b ∧ d' = corec f b by
    obtain ⟨b, hb, rfl⟩ := hinv
    exact (hstep b hb).1
  induction hreach with
  | refl => exact ⟨a, ha, rfl⟩
  | tail _ hch ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    obtain ⟨dir, hchild⟩ := hch
    have hpres := (hstep b hb).2
    unfold Child at hchild
    rw [destView_corec] at hchild
    cases hfb : f b <;> rw [hfb] at hchild hpres
    · exact ⟨_, hpres, hchild.2⟩
    · exact hchild.elim
    · exact ⟨_, hpres, hchild.2⟩
    · exact ⟨_, hpres, hchild.2⟩
    · rcases hchild with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · exact ⟨_, hpres.1, hEq⟩
      · exact ⟨_, hpres.2, hEq⟩
    · exact hchild.elim
    · exact ⟨_, hpres, hchild.2⟩
    · rcases hchild with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · exact ⟨_, hpres.1, hEq⟩
      · exact ⟨_, hpres.2, hEq⟩

/-! ### Traces and Global Trace Condition (Definition 7) -/

/-- A tracked position in a judgment `Γ ⊢ t : B₀ → ⋯ → Bₖ₋₁ → N`: either a context variable
`var x` or an argument type index `arg i` (`0 ≤ i < k`). -/
inductive TracePos : Type where
  | var : Var → TracePos
  | arg : ℕ → TracePos
  deriving DecidableEq

/-- Color of a trace arrow in Figure 1: `blue` (stationary) or `red` (progressing). -/
inductive TraceColor : Type where
  | blue : TraceColor
  | red : TraceColor
  deriving DecidableEq

/-- Type at trace position `p` in judgment `(Γ, A)`. -/
def TracePos.typeAt (Γ : Ctx) (A : SimpleType) : TracePos → Option SimpleType
  | .var x => Γ.lookup x
  | .arg i => A.argTypes[i]?

/-- Map a variable renaming `ρ` across a `TracePos`. -/
@[expose] def TracePos.mapVar (ρ : Var → Var) : TracePos → TracePos
  | .var x => .var (ρ x)
  | .arg i => .arg i

@[simp] theorem TracePos.mapVar_var (ρ : Var → Var) (x : Var) :
    TracePos.mapVar ρ (.var x) = .var (ρ x) := by rfl

@[simp] theorem TracePos.mapVar_arg (ρ : Var → Var) (i : ℕ) :
    TracePos.mapVar ρ (.arg i) = .arg i := by rfl

/-- One-step trace relation `TraceStep d dir col p q` from conclusion position `p` to premise
position `q` along child direction `dir` with color `col`, matching Figure 1 (`fig:WST-rulesTraces`)
and Definition 7.1 verbatim. -/
def TraceStep (d : PreDeriv) (dir : Bool) (col : TraceColor) (p q : TracePos) : Prop :=
  match d.destView with
  | .wk _ _ A sub =>
      dir = false ∧ col = .blue ∧
      ((∃ x, p = .var x ∧ q = .var x ∧ x ∈ sub.ctx.dom) ∨
       (∃ i, i < A.argTypes.length ∧ p = .arg i ∧ q = .arg i))
  | .var _ _ _ => False
  | .abs Γ x _ B _ _ =>
      dir = false ∧ col = .blue ∧
      ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
       (p = .arg 0 ∧ q = .var x) ∨
       (∃ i, i < B.argTypes.length ∧ p = .arg (i + 1) ∧ q = .arg i))
  | .apVar Γ _ x _ B _ =>
      dir = false ∧ col = .blue ∧
      ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
       (p = .var x ∧ q = .arg 0) ∨
       (∃ i, i < B.argTypes.length ∧ p = .arg i ∧ q = .arg (i + 1)))
  | .apNotVar Γ _ _ _ C _ _ =>
      match dir with
      | false =>
          col = .blue ∧
          ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
           (∃ i, i < C.argTypes.length ∧ p = .arg i ∧ q = .arg (i + 1)))
      | true =>
          col = .blue ∧ ∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom
  | .zero _ => False
  | .succ Γ _ _ =>
      dir = false ∧ col = .blue ∧ ∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom
  | .cond Γ _ _ B _ _ =>
      match dir with
      | false =>
          col = .blue ∧
          ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
           (∃ i, i < B.argTypes.length ∧ p = .arg (i + 1) ∧ q = .arg i))
      | true =>
          (col = .blue ∧ ∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
          (col = .red ∧ p = .arg 0 ∧ q = .arg 0) ∨
          (col = .blue ∧ ∃ i, i < B.argTypes.length ∧ p = .arg (i + 1) ∧ q = .arg (i + 1))

/-- Every red trace step occurs at a `cond` rule along its right premise (`dir = true`) from
`arg 0` to `arg 0`. -/
theorem traceStep_red_iff {d : PreDeriv} {dir : Bool} {p q : TracePos} :
    TraceStep d dir .red p q ↔
      (∃ Γ t s B l r, d.destView = .cond Γ t s B l r) ∧
        dir = true ∧ p = .arg 0 ∧ q = .arg 0 := by
  unfold TraceStep
  cases h : d.destView with
  | wk _ _ _ _ | var _ _ _ | abs _ _ _ _ _ _ | apVar _ _ _ _ _ _ | zero _ | succ _ _ _ =>
    simp
  | apNotVar _ _ _ _ _ _ _ =>
    cases dir <;> simp
  | cond Γ t s B l r =>
    cases dir with
    | false => simp
    | true =>
      simp only [reduceCtorEq, false_and, false_or, true_and, or_false]
      constructor
      · intro hpq; exact ⟨⟨Γ, t, s, B, l, r, rfl⟩, hpq⟩
      · rintro ⟨_, hpq⟩; exact hpq

/-- Every valid trace step preserves `TracePos.typeAt`. -/
theorem traceStep_preserves_typeAt {d d' : PreDeriv} {dir : Bool} {col : TraceColor}
    {p q : TracePos} (hv : d.ValidRoot) (hc : d.Child dir d')
    (hs : TraceStep d dir col p q) :
    p.typeAt d.ctx d.ty = q.typeAt d'.ctx d'.ty := by
  unfold ValidRoot at hv
  unfold Child at hc
  unfold TraceStep at hs
  conv_lhs => unfold ctx ty
  cases h : d.destView <;> rw [h] at hv hc hs
  · rcases hc with ⟨rfl, rfl⟩
    rcases hv with ⟨hsub, _, hty⟩
    rcases hs with ⟨_, _, ⟨x, rfl, rfl, hx⟩ | ⟨i, _, rfl, rfl⟩⟩
    · obtain ⟨B, hB⟩ := Ctx.mem_dom_iff.1 hx
      simp [TracePos.typeAt, Ctx.lookup_eq_some_iff.2 hB, Ctx.lookup_eq_some_iff.2 (hsub _ hB)]
    · simp [TracePos.typeAt, hty]
  · exact hc.elim
  · rename_i Γ x A B body sub
    rcases hc with ⟨rfl, rfl⟩
    rcases hv with ⟨hx, hctx, _, hty⟩
    rcases hs with ⟨_, _, ⟨y, rfl, rfl, hy⟩ | ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩⟩
    · obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hy
      have hC' : (y, C) ∈ d'.ctx.bindings := by rw [hctx]; exact List.mem_cons_of_mem _ hC
      simp [TracePos.typeAt, Ctx.lookup_eq_some_iff.2 hC, Ctx.lookup_eq_some_iff.2 hC']
    · have hx' : (x, A) ∈ d'.ctx.bindings := by rw [hctx]; exact List.mem_cons_self
      simp [TracePos.typeAt, SimpleType.argTypes_arrow, Ctx.lookup_eq_some_iff.2 hx']
    · simp [TracePos.typeAt, SimpleType.argTypes_arrow, hty]
  · rcases hc with ⟨rfl, rfl⟩
    rcases hv with ⟨hxA, hctx, _, hty⟩
    rcases hs with ⟨_, _, ⟨y, rfl, rfl, hy⟩ | ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩⟩
    · simp [TracePos.typeAt, hctx]
    · simp [TracePos.typeAt, hty, SimpleType.argTypes_arrow, Ctx.lookup_eq_some_iff.2 hxA]
    · simp [TracePos.typeAt, hty, SimpleType.argTypes_arrow]
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hv with ⟨_, hctxL, _, htyL, _, _, _⟩
      rcases hs with ⟨_, ⟨y, rfl, rfl, _⟩ | ⟨i, _, rfl, rfl⟩⟩
      · simp [TracePos.typeAt, hctxL]
      · simp [TracePos.typeAt, htyL, SimpleType.argTypes_arrow]
    · rcases hv with ⟨_, _, _, _, hctxR, _, _⟩
      rcases hs with ⟨_, y, rfl, rfl, _⟩
      simp [TracePos.typeAt, hctxR]
  · exact hc.elim
  · rcases hc with ⟨rfl, rfl⟩
    rcases hv with ⟨hctx, _, _⟩
    rcases hs with ⟨_, _, y, rfl, rfl, _⟩
    simp [TracePos.typeAt, hctx]
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hv with ⟨hctxL, _, htyL, _, _, _⟩
      rcases hs with ⟨_, ⟨y, rfl, rfl, _⟩ | ⟨i, _, rfl, rfl⟩⟩
      · simp [TracePos.typeAt, hctxL]
      · simp [TracePos.typeAt, SimpleType.argTypes_arrow, htyL]
    · rcases hv with ⟨_, _, _, hctxR, _, htyR⟩
      rcases hs with ⟨_, y, rfl, rfl, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, i, _, rfl, rfl⟩
      · simp [TracePos.typeAt, hctxR]
      · simp [TracePos.typeAt, htyR, SimpleType.argTypes_arrow]
      · simp [TracePos.typeAt, htyR, SimpleType.argTypes_arrow]

/-- An infinite branch `π` starting at root node `d` (Definition 7.2). -/
structure InfBranch (d : PreDeriv) where
  /-- Sequence of nodes along the branch. -/
  node : ℕ → PreDeriv
  /-- Sequence of premise directions along the branch. -/
  dir : ℕ → Bool
  /-- The branch starts at `d`. -/
  root : node 0 = d
  /-- Each step moves to a valid child premise. -/
  step : ∀ k, (node k).Child (dir k) (node (k + 1))

theorem InfBranch.reachable {d : PreDeriv} (π : InfBranch d) (k : ℕ) :
    d.Reachable (π.node k) := by
  induction k with
  | zero => rw [π.root]
  | succ k ih => exact reachable_trans ih (reachable_child (π.step k))

/-- Tail of an infinite branch starting at index `m`. -/
def InfBranch.drop {d : PreDeriv} (π : InfBranch d) (m : ℕ) : InfBranch (π.node m) where
  node k := π.node (m + k)
  dir k := π.dir (m + k)
  root := by simp
  step k := by simpa [Nat.add_assoc] using π.step (m + k)

/-- Prepend a child edge `d →_{dir} d'` to an infinite branch starting at `d'`. -/
def InfBranch.cons {d d' : PreDeriv} {dir : Bool} (hc : d.Child dir d')
    (π : InfBranch d') : InfBranch d where
  node
    | 0 => d
    | k + 1 => π.node k
  dir
    | 0 => dir
    | k + 1 => π.dir k
  root := rfl
  step k := by
    cases k with
    | zero => simpa [π.root] using hc
    | succ k => exact π.step k

/-- An infinitely progressing trace following branch `π` starting at index `k₀`
(Definition 7.2–4). -/
abbrev IsInfProgressingTrace {d : PreDeriv} (π : InfBranch d) (k₀ : ℕ)
    (pos : ℕ → TracePos) (col : ℕ → TraceColor) : Prop :=
  (∀ k, TraceStep (π.node (k₀ + k)) (π.dir (k₀ + k)) (col k) (pos k) (pos (k + 1))) ∧
  (∀ N, ∃ k ≥ N, col k = .red)

/-- Global Trace Condition (Definition 7.4): every infinite branch admits a tail with an
infinitely progressing trace. -/
abbrev SatisfiesGTC (d : PreDeriv) : Prop :=
  ∀ π : InfBranch d, ∃ k₀ pos col, IsInfProgressingTrace π k₀ pos col

/-- Shifting an infinitely progressing trace forward by `m` steps yields another infinitely
progressing trace. -/
theorem IsInfProgressingTrace.shift {d : PreDeriv} {π : InfBranch d} {k₀ : ℕ}
    {pos : ℕ → TracePos} {col : ℕ → TraceColor}
    (h : IsInfProgressingTrace π k₀ pos col) (m : ℕ) :
    IsInfProgressingTrace π (k₀ + m) (fun k => pos (m + k)) (fun k => col (m + k)) := by
  refine ⟨fun k => ?_, fun N => ?_⟩
  · simpa [Nat.add_assoc] using h.1 (m + k)
  · obtain ⟨k, hk, hred⟩ := h.2 (m + N)
    refine ⟨k - m, by omega, ?_⟩
    have hEq : m + (k - m) = k := by omega
    dsimp only; rw [hEq]; exact hred

/-- GTC is inherited by every child subderivation. -/
theorem SatisfiesGTC.child {d d' : PreDeriv} {dir : Bool}
    (hd : d.SatisfiesGTC) (hc : d.Child dir d') : d'.SatisfiesGTC := by
  intro π
  obtain ⟨k₀, pos, col, htr⟩ := hd (π.cons hc)
  cases k₀ with
  | zero =>
    refine ⟨0, fun k => pos (k + 1), fun k => col (k + 1), ?_, ?_⟩
    · intro k; simpa [InfBranch.cons] using htr.1 (k + 1)
    · intro N
      obtain ⟨k, hk, hred⟩ := htr.2 (N + 1)
      cases k with
      | zero => omega
      | succ k => exact ⟨k, by omega, hred⟩
  | succ k₀ =>
    refine ⟨k₀, pos, col, fun k => ?_, htr.2⟩
    simpa [InfBranch.cons, Nat.succ_add] using htr.1 k

/-- GTC is inherited by every reachable subderivation. -/
theorem SatisfiesGTC.reachable {d d' : PreDeriv}
    (hd : d.SatisfiesGTC) (hreach : d.Reachable d') : d'.SatisfiesGTC := by
  induction hreach with
  | refl => exact hd
  | tail _ hch ih =>
    obtain ⟨dir, hc⟩ := hch
    exact ih.child hc

/-- If a derivation node `d` satisfies `Valid` and `d'` is a valid child, then a non-variable
position never becomes `var` except via `abs`, and a variable `y` not in `d.term.fv` stays
outside `term.fv` along any `var → var` chain — hence can NEVER reach an `arg` position! -/
theorem var_mem_fv_of_reaches_arg {d : PreDeriv} (hv : d.Valid)
    (π : InfBranch d) {k₀ : ℕ} {pos : ℕ → TracePos} {col : ℕ → TraceColor}
    (hstep : ∀ k, TraceStep (π.node (k₀ + k)) (π.dir (k₀ + k)) (col k) (pos k) (pos (k + 1)))
    {k m : ℕ} {y : Var} {i : ℕ}
    (hkm : k < m) (hk : pos k = .var y) (hm : pos m = .arg i) :
    y ∈ (π.node (k₀ + k)).term.fv := by
  -- Induction on `m - k`
  obtain ⟨delta, hdelta⟩ : ∃ delta, m = k + delta + 1 := ⟨m - k - 1, by omega⟩
  subst hdelta; clear hkm
  have hvar_arg : ∀ (e : PreDeriv) (dir : Bool) (c : TraceColor) (y : Var) (j : ℕ),
      TraceStep e dir c (.var y) (.arg j) → y ∈ e.term.fv := by
    intro e dir c y j hs
    unfold TraceStep at hs; unfold term
    cases hd : e.destView <;> rw [hd] at hs
    · rcases hs with ⟨_, _, ⟨_, _, hq, _⟩ | ⟨_, _, hp, _⟩⟩
      · simp at hq
      · simp at hp
    · exact hs.elim
    · rcases hs with ⟨_, _, ⟨_, _, hq, _⟩ | ⟨hp, _⟩ | ⟨_, _, hp, _⟩⟩
      · simp at hq
      · simp at hp
      · simp at hp
    · rcases hs with ⟨_, _, ⟨_, _, hq, _⟩ | ⟨hp, _⟩ | ⟨_, _, hp, _⟩⟩
      · simp at hq
      · cases hp; simp
      · simp at hp
    · cases dir
      · rcases hs with ⟨_, ⟨_, _, hq, _⟩ | ⟨_, _, hp, _⟩⟩
        · simp at hq
        · simp at hp
      · rcases hs with ⟨_, _, _, hq, _⟩; simp at hq
    · exact hs.elim
    · rcases hs with ⟨_, _, _, _, hq, _⟩; simp at hq
    · cases dir
      · rcases hs with ⟨_, ⟨_, _, hq, _⟩ | ⟨_, _, hp, _⟩⟩
        · simp at hq
        · simp at hp
      · rcases hs with ⟨_, _, _, hq, _⟩ | ⟨_, hp, _⟩ | ⟨_, _, _, hp, _⟩
        · simp at hq
        · simp at hp
        · simp at hp
  induction delta generalizing k y with
  | zero =>
    have hs := hstep k
    rw [hk, hm] at hs
    exact hvar_arg _ _ _ _ _ hs
  | succ delta ih =>
    cases hp1 : pos (k + 1) with
    | arg j =>
      have hs := hstep k
      rw [hk, hp1] at hs
      exact hvar_arg _ _ _ _ _ hs
    | var z =>
      have hs := hstep k
      rw [hk, hp1] at hs
      have hch := π.step (k₀ + k)
      have hvr := hv (π.node (k₀ + k)) (π.reachable (k₀ + k))
      have hih : z ∈ (π.node (k₀ + (k + 1))).term.fv := by
        apply ih (k := k + 1) (y := z) hp1
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
      have hnode : k₀ + (k + 1) = (k₀ + k) + 1 := by omega
      rw [hnode] at hih
      unfold TraceStep at hs
      unfold Child at hch
      unfold ValidRoot at hvr
      unfold term
      cases hd : (π.node (k₀ + k)).destView <;> rw [hd] at hs hch hvr
      · rcases hch with ⟨_, hnext⟩
        rw [hnext] at hih
        rcases hs with ⟨_, _, ⟨x', h1, h2, _⟩ | ⟨_, _, h1, _⟩⟩
        · cases h1; cases h2; rw [← hvr.2.1]; exact hih
        · simp at h1
      · exact hch.elim
      · rcases hch with ⟨_, hnext⟩
        rw [hnext] at hih
        rcases hvr with ⟨hx, _, hbody, _⟩
        rcases hs with ⟨_, _, ⟨y', h1, h2, hy'⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩⟩
        · cases h1; cases h2
          rw [Term.fv_abs, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨hbody ▸ hih, fun heq => hx (heq ▸ hy')⟩
        · simp at h1
        · simp at h1
      · rcases hch with ⟨_, hnext⟩
        rw [hnext] at hih
        rcases hvr with ⟨_, _, ht, _⟩
        rcases hs with ⟨_, _, ⟨y', h1, h2, _⟩ | ⟨_, h2⟩ | ⟨_, _, h1, _⟩⟩
        · cases h1; cases h2
          rw [Term.fv_app]; exact Or.inl (ht ▸ hih)
        · simp at h2
        · simp at h1
      · rcases hch with ⟨hdir, hnext⟩ | ⟨hdir, hnext⟩
        · rw [hdir] at hs; rw [hnext] at hih
          rcases hvr with ⟨_, _, ht, _, _, _, _⟩
          rcases hs with ⟨_, ⟨y', h1, h2, _⟩ | ⟨_, _, h1, _⟩⟩
          · cases h1; cases h2; rw [Term.fv_app]; exact Or.inl (ht ▸ hih)
          · simp at h1
        · rw [hdir] at hs; rw [hnext] at hih
          rcases hvr with ⟨_, _, _, _, _, hs', _⟩
          rcases hs with ⟨_, y', h1, h2, _⟩
          cases h1; cases h2; rw [Term.fv_app]; exact Or.inr (hs' ▸ hih)
      · exact hch.elim
      · rcases hch with ⟨_, hnext⟩
        rw [hnext] at hih
        rcases hvr with ⟨_, ht, _⟩
        rcases hs with ⟨_, _, y', h1, h2, _⟩
        cases h1; cases h2; rw [Term.fv_succ]; exact ht ▸ hih
      · rcases hch with ⟨hdir, hnext⟩ | ⟨hdir, hnext⟩
        · rw [hdir] at hs; rw [hnext] at hih
          rcases hvr with ⟨_, ht, _, _, _, _⟩
          rcases hs with ⟨_, ⟨y', h1, h2, _⟩ | ⟨_, _, h1, _⟩⟩
          · cases h1; cases h2; rw [Term.fv_cond]; exact Or.inl (ht ▸ hih)
          · simp at h1
        · rw [hdir] at hs; rw [hnext] at hih
          rcases hvr with ⟨_, _, _, _, hs', _⟩
          rcases hs with ⟨_, y', h1, h2, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, h1, _⟩
          · cases h1; cases h2; rw [Term.fv_cond]; exact Or.inr (hs' ▸ hih)
          · simp at h1
          · simp at h1

/-- Along any infinitely progressing trace in a valid derivation, every tracked variable `var y`
at step `k` lies in the free variables of the subject term at that node. -/
theorem var_mem_fv_of_infProgressing {d : PreDeriv} (hv : d.Valid)
    {π : InfBranch d} {k₀ : ℕ} {pos : ℕ → TracePos} {col : ℕ → TraceColor}
    (htr : IsInfProgressingTrace π k₀ pos col) {k : ℕ} {y : Var}
    (hk : pos k = .var y) : y ∈ (π.node (k₀ + k)).term.fv := by
  obtain ⟨m, hm, hred⟩ := htr.2 (k + 1)
  have hm_step := htr.1 m
  rw [hred, traceStep_red_iff] at hm_step
  exact var_mem_fv_of_reaches_arg hv π htr.1 (by omega) hk hm_step.2.2.1

/-- Strip any finite leading prefix of `wk` rules from a valid `PreDeriv` with `NoInfWk`,
returning a subderivation with a non-`wk` root, identical subject and type, and
`sub.ctx ⊆ d.ctx`. -/
theorem stripWk {d : PreDeriv} (hv : d.Valid) (hwk : d.NoInfWk) :
    ∃ d', d.Reachable d' ∧ d'.ctx.Subset d.ctx ∧ d'.term = d.term ∧ d'.ty = d.ty ∧
      (∀ Γ t A sub, d'.destView ≠ .wk Γ t A sub) := by
  have hacc := hwk.root
  induction hacc with
  | intro x _ ih =>
    cases hx : x.destView with
    | wk Γ t A sub =>
      have hvr := hv.root
      unfold ValidRoot at hvr; rw [hx] at hvr
      have hch : x.Child false sub := by unfold Child; rw [hx]; exact ⟨rfl, rfl⟩
      have hwkstep : x.WkStep sub := ⟨Γ, t, A, hx⟩
      obtain ⟨d', hreach, hsub, hterm, hty, hnonwk⟩ :=
        ih sub hwkstep (hv.child hch) (hwk.child hch)
      refine ⟨d', reachable_trans (reachable_child hch) hreach, ?_, ?_, ?_, hnonwk⟩
      · unfold ctx; rw [hx]; exact Ctx.subset_trans hsub hvr.1
      · unfold term; rw [hx]; exact hterm.trans hvr.2.1
      · unfold ty; rw [hx]; exact hty.trans hvr.2.2
    | _ =>
      refine ⟨x, reachable_refl x, Ctx.subset_refl _, rfl, rfl, ?_⟩
      intro _ _ _ _ heq; rw [hx] at heq; exact nomatch heq

end PreDeriv

/-! ### Derivations, Proofs, `WTyped`, and `GTC` (Definitions 6 & 7) -/

/-- A derivation tree in the typing system of Figure 1 (Definition 6.2). -/
@[ext]
structure Derivation where
  /-- Underlying coinductive derivation tree. -/
  tree : PreDeriv
  /-- Every reachable node is locally valid. -/
  valid : tree.Valid
  /-- No infinite nesting of the `wk` rule. -/
  noInfWk : tree.NoInfWk

/-- Context of a derivation's root judgment. -/
abbrev Derivation.ctx (D : Derivation) : Ctx := D.tree.ctx

/-- Subject term of a derivation's root judgment. -/
abbrev Derivation.term (D : Derivation) : Term := D.tree.term

/-- Derived type of a derivation's root judgment. -/
abbrev Derivation.ty (D : Derivation) : SimpleType := D.tree.ty

/-- Judgment `Γ ⊢ t : A` is derivable (Definition 6.3). -/
abbrev Derivable (Γ : Ctx) (t : Term) (A : SimpleType) : Prop :=
  ∃ D : Derivation, D.ctx = Γ ∧ D.term = t ∧ D.ty = A

/-- Term `t` is well-typed (`t ∈ WTyped`, Definition 6.3). -/
abbrev WTyped (t : Term) : Prop := ∃ Γ A, Derivable Γ t A

/-- A proof is a derivation satisfying the Global Trace Condition (Definition 7.4). -/
@[ext]
structure Proof extends Derivation where
  /-- Global Trace Condition on all infinite branches. -/
  gtc : tree.SatisfiesGTC

/-- Judgment `Γ ⊢ t : A` is provable (Definition 7.4). -/
abbrev Provable (Γ : Ctx) (t : Term) (A : SimpleType) : Prop :=
  ∃ P : Proof, P.ctx = Γ ∧ P.term = t ∧ P.ty = A

/-- Term `t` belongs to `GTC` (Definition 7.5). -/
abbrev InGTC (t : Term) : Prop := ∃ Γ A, Provable Γ t A

/-- Every provable judgment is derivable. -/
theorem Provable.derivable {Γ : Ctx} {t : Term} {A : SimpleType} (h : Provable Γ t A) :
    Derivable Γ t A := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact ⟨P.toDerivation, h1, h2, h3⟩

/-- Every term in `GTC` is well-typed (`GTC ⊆ WTyped`). -/
theorem InGTC.wTyped {t : Term} (h : InGTC t) : WTyped t := by
  obtain ⟨Γ, A, hp⟩ := h
  exact ⟨Γ, A, hp.derivable⟩

/-- Every free variable of a derivable term occurs in the typing context domain. -/
theorem Derivation.fv_subset_dom (D : Derivation) :
    ∀ x ∈ D.term.fv, x ∈ D.ctx.dom := by
  intro x hx
  obtain ⟨n, hn⟩ := Term.mem_fv_iff.1 hx
  suffices h : ∀ (d : PreDeriv), d.Valid → d.NoInfWk → x ∈ (d.term.trunc n).fv → x ∈ d.ctx.dom by
    exact h D.tree D.valid D.noInfWk hn
  clear hx hn D
  induction n with
  | zero =>
    intro d _ _ h0; simp at h0
  | succ n ih =>
    intro d hv hwk hn
    obtain ⟨d', hreach, hsub, hterm, _, hnonwk⟩ := PreDeriv.stripWk hv hwk
    apply Ctx.dom_subset_of_subset hsub
    rw [← hterm] at hn
    have hv' : d'.Valid := fun e he => hv e (PreDeriv.reachable_trans hreach he)
    have hwk' : d'.NoInfWk := fun e he => hwk e (PreDeriv.reachable_trans hreach he)
    have hvr := hv'.root
    unfold PreDeriv.ValidRoot at hvr
    unfold PreDeriv.term at hn
    unfold PreDeriv.ctx
    cases hd' : d'.destView <;> rw [hd'] at hvr hn
    · exact (hnonwk _ _ _ _ hd').elim
    · simp only [Term.trunc_succ_var, LNBotTerm.fv_fvar, Finset.mem_singleton] at hn
      subst hn; exact Ctx.mem_dom_iff.2 ⟨_, hvr⟩
    · rename_i Γ y A B body sub
      rcases hvr with ⟨hy, hctx, hbody, _⟩
      simp only [Term.trunc_succ_abs, LNBotTerm.fv_abs] at hn
      have hx_close : x ∈ (LNRowTerm.closeRec 0 y body.ln).fv :=
        LNRowTerm.mem_fv_iff.2 ⟨n, hn⟩
      rw [LNRowTerm.fv_closeRec, Set.mem_sdiff, Set.mem_singleton_iff] at hx_close
      have hch : d'.Child false sub := by unfold PreDeriv.Child; rw [hd']; exact ⟨rfl, rfl⟩
      have hsub_fv : x ∈ (sub.term.trunc n).fv := by
        rw [hbody, Term.trunc_eq_ln_trunc]
        have hmem_trunc : ∀ m k (u : LNRowTerm),
            x ∈ (LNRowTerm.trunc m (LNRowTerm.closeRec k y u)).fv →
            x ∈ (LNRowTerm.trunc m u).fv := by
          intro m
          induction m with
          | zero => intro _ _ h0; simp at h0
          | succ m ihm =>
            intro k u hu
            cases hdu : u.destView with
            | bvar j =>
              have hu' := (LNRowTerm.mkView_destView u).symm
              rw [hdu, LNRowTerm.mkView_bvar] at hu'; subst hu'; simp at hu
            | fvar z =>
              have hu' := (LNRowTerm.mkView_destView u).symm
              rw [hdu, LNRowTerm.mkView_fvar] at hu'; subst hu'
              rw [LNRowTerm.closeRec_fvar] at hu
              by_cases hzy : z = y
              · simp [hzy] at hu
              · simpa [hzy] using hu
            | abs C b =>
              have hu' := (LNRowTerm.mkView_destView u).symm
              rw [hdu, LNRowTerm.mkView_abs] at hu'; subst hu'
              rw [LNRowTerm.closeRec_abs, LNRowTerm.trunc_succ_abs, LNBotTerm.fv_abs] at hu
              rw [LNRowTerm.trunc_succ_abs, LNBotTerm.fv_abs]
              exact ihm (k + 1) b hu
            | app a b =>
              have hu' := (LNRowTerm.mkView_destView u).symm
              rw [hdu, LNRowTerm.mkView_app] at hu'; subst hu'
              rw [LNRowTerm.closeRec_app, LNRowTerm.trunc_succ_app, LNBotTerm.fv_app,
                Finset.mem_union] at hu
              rw [LNRowTerm.trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union]
              exact hu.imp (ihm k a) (ihm k b)
            | zero =>
              have hu' := (LNRowTerm.mkView_destView u).symm
              rw [hdu, LNRowTerm.mkView_zero] at hu'; subst hu'; simp at hu
            | succ a =>
              have hu' := (LNRowTerm.mkView_destView u).symm
              rw [hdu, LNRowTerm.mkView_succ] at hu'; subst hu'
              rw [LNRowTerm.closeRec_succ, LNRowTerm.trunc_succ_succ, LNBotTerm.fv_succ] at hu
              rw [LNRowTerm.trunc_succ_succ, LNBotTerm.fv_succ]
              exact ihm k a hu
            | cond a b =>
              have hu' := (LNRowTerm.mkView_destView u).symm
              rw [hdu, LNRowTerm.mkView_cond] at hu'; subst hu'
              rw [LNRowTerm.closeRec_cond, LNRowTerm.trunc_succ_cond, LNBotTerm.fv_cond,
                Finset.mem_union] at hu
              rw [LNRowTerm.trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union]
              exact hu.imp (ihm k a) (ihm k b)
        exact hmem_trunc n 0 body.ln hn
      have hx_dom := ih sub (hv'.child hch) (hwk'.child hch) hsub_fv
      rw [hctx, Ctx.dom_cons, Finset.mem_insert] at hx_dom
      exact hx_dom.resolve_left hx_close.2
    · rename_i Γ t y A B sub
      rcases hvr with ⟨hyA, hctx, ht, _⟩
      simp only [Term.trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
      rcases hn with h1 | h2
      · have hch : d'.Child false sub := by unfold PreDeriv.Child; rw [hd']; exact ⟨rfl, rfl⟩
        rw [← hctx]
        exact ih sub (hv'.child hch) (hwk'.child hch) (ht.symm ▸ h1)
      · have hx_eq : x = y := by
          cases n with
          | zero => simp at h2
          | succ n => simpa using h2
        subst hx_eq; exact Ctx.mem_dom_iff.2 ⟨A, hyA⟩
    · rename_i Γ t s B C subL subR
      rcases hvr with ⟨_, hctxL, ht, _, hctxR, hs, _⟩
      simp only [Term.trunc_succ_app, LNBotTerm.fv_app, Finset.mem_union] at hn
      rcases hn with h1 | h2
      · have hch : d'.Child false subL := by
          unfold PreDeriv.Child; rw [hd']; exact Or.inl ⟨rfl, rfl⟩
        rw [← hctxL]
        exact ih subL (hv'.child hch) (hwk'.child hch) (ht.symm ▸ h1)
      · have hch : d'.Child true subR := by
          unfold PreDeriv.Child; rw [hd']; exact Or.inr ⟨rfl, rfl⟩
        rw [← hctxR]
        exact ih subR (hv'.child hch) (hwk'.child hch) (hs.symm ▸ h2)
    · simp at hn
    · rename_i Γ t sub
      rcases hvr with ⟨hctx, ht, _⟩
      simp only [Term.trunc_succ_succ, LNBotTerm.fv_succ] at hn
      have hch : d'.Child false sub := by unfold PreDeriv.Child; rw [hd']; exact ⟨rfl, rfl⟩
      rw [← hctx]
      exact ih sub (hv'.child hch) (hwk'.child hch) (ht.symm ▸ hn)
    · rename_i Γ t s B subL subR
      rcases hvr with ⟨hctxL, ht, _, hctxR, hs, _⟩
      simp only [Term.trunc_succ_cond, LNBotTerm.fv_cond, Finset.mem_union] at hn
      rcases hn with h1 | h2
      · have hch : d'.Child false subL := by
          unfold PreDeriv.Child; rw [hd']; exact Or.inl ⟨rfl, rfl⟩
        rw [← hctxL]
        exact ih subL (hv'.child hch) (hwk'.child hch) (ht.symm ▸ h1)
      · have hch : d'.Child true subR := by
          unfold PreDeriv.Child; rw [hd']; exact Or.inr ⟨rfl, rfl⟩
        rw [← hctxR]
        exact ih subR (hv'.child hch) (hwk'.child hch) (hs.symm ▸ h2)

/-! ### Cross-Module Equation API and Rule Constructors for `Proof` -/

namespace PreDeriv

theorem ctx_eq (d : PreDeriv) :
    d.ctx = match d.destView with
      | .wk Γ _ _ _ => Γ
      | .var Γ _ _ => Γ
      | .abs Γ _ _ _ _ _ => Γ
      | .apVar Γ _ _ _ _ _ => Γ
      | .apNotVar Γ _ _ _ _ _ _ => Γ
      | .zero Γ => Γ
      | .succ Γ _ _ => Γ
      | .cond Γ _ _ _ _ _ => Γ := by rfl

theorem term_eq (d : PreDeriv) :
    d.term = match d.destView with
      | .wk _ t _ _ => t
      | .var _ x _ => Term.var x
      | .abs _ x A _ body _ => Term.abs x A body
      | .apVar _ t x _ _ _ => Term.app t (Term.var x)
      | .apNotVar _ t s _ _ _ _ => Term.app t s
      | .zero _ => Term.zero
      | .succ _ t _ => Term.succ t
      | .cond _ t s _ _ _ => Term.cond t s := by rfl

theorem ty_eq (d : PreDeriv) :
    d.ty = match d.destView with
      | .wk _ _ A _ => A
      | .var _ _ A => A
      | .abs _ _ A B _ _ => .arrow A B
      | .apVar _ _ _ _ B _ => B
      | .apNotVar _ _ _ _ C _ _ => C
      | .zero _ => .nat
      | .succ _ _ _ => .nat
      | .cond _ _ _ B _ _ => .arrow .nat B := by rfl

theorem child_iff (d : PreDeriv) (dir : Bool) (d' : PreDeriv) :
    d.Child dir d' ↔ match d.destView with
      | .wk _ _ _ sub => dir = false ∧ d' = sub
      | .var _ _ _ => False
      | .abs _ _ _ _ _ sub => dir = false ∧ d' = sub
      | .apVar _ _ _ _ _ sub => dir = false ∧ d' = sub
      | .apNotVar _ _ _ _ _ subL subR => (dir = false ∧ d' = subL) ∨ (dir = true ∧ d' = subR)
      | .zero _ => False
      | .succ _ _ sub => dir = false ∧ d' = sub
      | .cond _ _ _ _ subL subR => (dir = false ∧ d' = subL) ∨ (dir = true ∧ d' = subR) := by rfl

theorem validRoot_iff (d : PreDeriv) :
    d.ValidRoot ↔ match d.destView with
      | .wk Γ t A sub => sub.ctx.Subset Γ ∧ sub.term = t ∧ sub.ty = A
      | .var Γ x A => (x, A) ∈ Γ.bindings
      | .abs Γ x A B body sub =>
          ∃ hx : x ∉ Γ.dom, sub.ctx = Γ.cons x A hx ∧ sub.term = body ∧ sub.ty = B
      | .apVar Γ t x A B sub =>
          (x, A) ∈ Γ.bindings ∧ sub.ctx = Γ ∧ sub.term = t ∧ sub.ty = .arrow A B
      | .apNotVar Γ t s B C subL subR =>
          ¬ s.isVar ∧ subL.ctx = Γ ∧ subL.term = t ∧ subL.ty = .arrow B C ∧
          subR.ctx = Γ ∧ subR.term = s ∧ subR.ty = B
      | .zero _ => True
      | .succ Γ t sub => sub.ctx = Γ ∧ sub.term = t ∧ sub.ty = .nat
      | .cond Γ t s B subL subR =>
          subL.ctx = Γ ∧ subL.term = t ∧ subL.ty = B ∧
          subR.ctx = Γ ∧ subR.term = s ∧ subR.ty = .arrow .nat B := by rfl

theorem traceStep_iff (d : PreDeriv) (dir : Bool) (col : TraceColor) (p q : TracePos) :
    TraceStep d dir col p q ↔ match d.destView with
      | .wk _ _ A sub =>
          dir = false ∧ col = .blue ∧
          ((∃ x, p = .var x ∧ q = .var x ∧ x ∈ sub.ctx.dom) ∨
           (∃ i, i < A.argTypes.length ∧ p = .arg i ∧ q = .arg i))
      | .var _ _ _ => False
      | .abs Γ x _ B _ _ =>
          dir = false ∧ col = .blue ∧
          ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
           (p = .arg 0 ∧ q = .var x) ∨
           (∃ i, i < B.argTypes.length ∧ p = .arg (i + 1) ∧ q = .arg i))
      | .apVar Γ _ x _ B _ =>
          dir = false ∧ col = .blue ∧
          ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
           (p = .var x ∧ q = .arg 0) ∨
           (∃ i, i < B.argTypes.length ∧ p = .arg i ∧ q = .arg (i + 1)))
      | .apNotVar Γ _ _ _ C _ _ =>
          match dir with
          | false =>
              col = .blue ∧
              ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
               (∃ i, i < C.argTypes.length ∧ p = .arg i ∧ q = .arg (i + 1)))
          | true =>
              col = .blue ∧ ∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom
      | .zero _ => False
      | .succ Γ _ _ =>
          dir = false ∧ col = .blue ∧ ∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom
      | .cond Γ _ _ B _ _ =>
          match dir with
          | false =>
              col = .blue ∧
              ((∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
               (∃ i, i < B.argTypes.length ∧ p = .arg (i + 1) ∧ q = .arg i))
          | true =>
              (col = .blue ∧ ∃ y, p = .var y ∧ q = .var y ∧ y ∈ Γ.dom) ∨
              (col = .red ∧ p = .arg 0 ∧ q = .arg 0) ∨
              (col = .blue ∧ ∃ i, i < B.argTypes.length ∧ p = .arg (i + 1) ∧ q = .arg (i + 1)) := by
  rfl

theorem wkStep_iff (d d' : PreDeriv) :
    d.WkStep d' ↔ ∃ Γ t A, d.destView = .wk Γ t A d' := by rfl

theorem valid_iff (d : PreDeriv) : d.Valid ↔ ∀ d', d.Reachable d' → d'.ValidRoot := by rfl

theorem noInfWk_iff (d : PreDeriv) :
    d.NoInfWk ↔ ∀ d', d.Reachable d' → Acc (fun y x => x.WkStep y) d' := by rfl

theorem isInfProgressingTrace_iff {d : PreDeriv} (π : InfBranch d) (k₀ : ℕ)
    (pos : ℕ → TracePos) (col : ℕ → TraceColor) :
    IsInfProgressingTrace π k₀ pos col ↔
      (∀ k, TraceStep (π.node (k₀ + k)) (π.dir (k₀ + k)) (col k) (pos k) (pos (k + 1))) ∧
      (∀ N, ∃ k ≥ N, col k = .red) := by rfl

theorem satisfiesGTC_iff (d : PreDeriv) :
    d.SatisfiesGTC ↔ ∀ π : InfBranch d, ∃ k₀ pos col, IsInfProgressingTrace π k₀ pos col := by rfl

/-- Helper: if `d` has no children, any reachable node equals `d`. -/
theorem reachable_of_no_child {d d' : PreDeriv} (hno : ∀ dir e, ¬ d.Child dir e)
    (hreach : d.Reachable d') : d' = d := by
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ =>
    obtain ⟨dir, hc⟩ := hstep
    exact (hno dir _ hc).elim

/-- Helper: build `Valid`, `NoInfWk`, and `SatisfiesGTC` for a single-step rule wrapper whose
children are already valid `NoInfWk` proofs. -/
theorem valid_of_root_and_children {d : PreDeriv} (hvr : d.ValidRoot)
    (hch : ∀ dir e, d.Child dir e → e.Valid) : d.Valid := by
  intro d' hreach
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hvr
  | head hstep hrest _ =>
    obtain ⟨dir, hc⟩ := hstep
    exact hch dir _ hc d' hrest

theorem noInfWk_of_root_and_children {d : PreDeriv}
    (hacc : Acc (fun y x => x.WkStep y) d)
    (hch : ∀ dir e, d.Child dir e → e.NoInfWk) : d.NoInfWk := by
  intro d' hreach
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hacc
  | head hstep hrest _ =>
    obtain ⟨dir, hc⟩ := hstep
    exact hch dir _ hc d' hrest

theorem gtc_of_children {d : PreDeriv} (hch : ∀ dir e, d.Child dir e → e.SatisfiesGTC) :
    d.SatisfiesGTC := by
  intro π
  have hc0 : d.Child (π.dir 0) (π.node 1) := by
    have h0 := π.step 0
    rw [π.root] at h0
    exact h0
  let π' : InfBranch (π.node 1) := π.drop 1
  obtain ⟨k₀, pos, col, htr⟩ := hch (π.dir 0) (π.node 1) hc0 π'
  refine ⟨1 + k₀, pos, col, fun k => ?_, htr.2⟩
  simpa [π', InfBranch.drop, Nat.add_assoc] using htr.1 k

end PreDeriv

theorem Derivation.ctx_eq (D : Derivation) : D.ctx = D.tree.ctx := by rfl
theorem Derivation.term_eq (D : Derivation) : D.term = D.tree.term := by rfl
theorem Derivation.ty_eq (D : Derivation) : D.ty = D.tree.ty := by rfl

end

end Papers.arxiv_2606_23573
