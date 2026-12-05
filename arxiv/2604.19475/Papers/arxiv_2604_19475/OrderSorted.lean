module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateo Sanabria, Carlos Varela, Camilo
   Rocha, Nicolas Cardozo, "Equational and Inductive Reasoning for Maude in Athena",
   arXiv:2604.19475, https://arxiv.org/abs/2604.19475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Batteries.Data.List.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Data.Set.Basic

import Mathlib.Data.List.Forall2

/-!
# Order-Sorted Signatures, Strictly Sensible Overloading, and Equational Theories

This module formalizes the order-sorted and membership equational logic foundations used in
Sanabria, Varela, Rocha, and Cardozo, *Equational and Inductive Reasoning for Maude in Athena*
(`arXiv:2604.19475`, Sections 2.1 and 3.1).

## Main definitions

- `OpDecl`, `OSSignature`: order-sorted signatures over a poset `(S, ≤)` of sorts.
- `SameKind`, `IsKindTop`, `HasKindTop`, `kindTop`: connected components (kinds) of `(S, ≤)`
  and unique maximal kind sorts.
- `ArgCompatible`, `OSSignature.StronglySensible`: argument compatibility and strong sensibility
  (`main.tex`, Definition `def:strong_sensible`).
- `OSSignature.MaximalArgBounding`, `OSSignature.StrictlySensible`, `OSSignature.maxRep`:
  maximal argument-bounding and strictly sensible signatures (`main.tex`, Definition
  `def:maxiam_argument_bounding`), together with unique maximal representatives `f*`.
- `RawTerm`, `RawTerm.HasSort`, `RawTerm.leastSort`: order-sorted terms, sort assignment, and
  unique least sorts in strongly sensible signatures.
- `OSEquation`, `StructAttr`, `OSMembership`, `OSTheory`: membership equational theories
  `ℰ = (Σ, E ∪ A)` with ACU structural attributes and constructor subsignatures `Ω ⊆ Σ`.
- `OSEqProvable`, `AEquiv`, `RewriteStepE`, `RewriteStepModA`: order-sorted equational
  deduction `=_ℰ` and rewriting modulo structural axioms `A`.
- `OSTheory.IsSortDecreasing`, `OSTheory.IsOperationallyTerminating`,
  `OSTheory.IsConfluentModA`, `OSTheory.IsGroundConfluentModA`,
  `OSTheory.IsSufficientlyComplete`: standing Maude functional-module properties.

## Main results

- `OSSignature.existsUnique_maxRep`: every argument-compatibility class in a strictly sensible
  signature admits a unique maximal representative `f*`.
- `RawTerm.HasSort.existsUnique_leastSort`: every well-sorted term over a strongly sensible
  signature has a unique least sort.
- `OSTheory.hasNonVarLHS_of_terminating`: operational termination and sort-decreasingness imply
  that no equation has a bare variable as its left-hand side.
-/

namespace Papers.arxiv_2604_19475

public section

universe u v w w'

/-! ### Sort posets and connected components (kinds) -/

/-- Two sorts lie in the same connected component (kind) of the sort poset `(S, ≤)`. -/
@[expose]
public def SameKind {S : Type u} [PartialOrder S] (s₁ s₂ : S) : Prop :=
  Relation.EqvGen (· ≤ ·) s₁ s₂

/-- `SameKind` is reflexive. -/
@[refl]
public theorem sameKind_refl {S : Type u} [PartialOrder S] (s : S) : SameKind s s :=
  Relation.EqvGen.refl s

/-- `SameKind` is symmetric. -/
@[symm]
public theorem sameKind_symm {S : Type u} [PartialOrder S] {s₁ s₂ : S}
    (h : SameKind s₁ s₂) : SameKind s₂ s₁ :=
  Relation.EqvGen.symm _ _ h

/-- `SameKind` is transitive. -/
public theorem sameKind_trans {S : Type u} [PartialOrder S] {s₁ s₂ s₃ : S}
    (h₁ : SameKind s₁ s₂) (h₂ : SameKind s₂ s₃) : SameKind s₁ s₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Comparable sorts lie in the same kind. -/
public theorem sameKind_of_le {S : Type u} [PartialOrder S] {s₁ s₂ : S}
    (h : s₁ ≤ s₂) : SameKind s₁ s₂ :=
  Relation.EqvGen.rel _ _ h

/-- Comparable sorts (reverse direction) lie in the same kind. -/
public theorem sameKind_of_ge {S : Type u} [PartialOrder S] {s₁ s₂ : S}
    (h : s₂ ≤ s₁) : SameKind s₁ s₂ :=
  sameKind_symm (sameKind_of_le h)

/-- A sort `k` is the top-most supersort (kind representative) of the connected component of `s`. -/
@[expose]
public def IsKindTop {S : Type u} [PartialOrder S] (s k : S) : Prop :=
  SameKind s k ∧ ∀ s', SameKind s s' → s' ≤ k

/-- The top-most supersort of a connected component is unique. -/
public theorem isKindTop_unique {S : Type u} [PartialOrder S] {s k₁ k₂ : S}
    (h₁ : IsKindTop s k₁) (h₂ : IsKindTop s k₂) : k₁ = k₂ :=
  le_antisymm (h₂.2 k₁ h₁.1) (h₁.2 k₂ h₂.1)

/-- Every connected component of `(S, ≤)` admits a greatest sort (its kind representative),
matching Maude's kind completion (`main.tex`, Section 2.1 and lines 1104–1106). -/
@[expose]
public def HasKindTop (S : Type u) [PartialOrder S] : Prop :=
  ∀ s : S, ∃ k : S, IsKindTop s k

/-- The unique top-most supersort of the connected component of `s`. -/
public noncomputable def kindTop {S : Type u} [PartialOrder S]
    (hTop : HasKindTop S) (s : S) : S :=
  (hTop s).choose

/-- `kindTop hTop s` satisfies `IsKindTop s`. -/
public theorem isKindTop_kindTop {S : Type u} [PartialOrder S]
    (hTop : HasKindTop S) (s : S) : IsKindTop s (kindTop hTop s) :=
  (hTop s).choose_spec

/-- Every sort lies in the same kind as its kind top. -/
public theorem sameKind_kindTop {S : Type u} [PartialOrder S]
    (hTop : HasKindTop S) (s : S) : SameKind s (kindTop hTop s) :=
  (isKindTop_kindTop hTop s).1

/-- Any sort in the connected component of `s` is below `kindTop hTop s`. -/
public theorem le_kindTop_of_sameKind {S : Type u} [PartialOrder S]
    (hTop : HasKindTop S) {s s' : S} (h : SameKind s s') : s' ≤ kindTop hTop s :=
  (isKindTop_kindTop hTop s).2 s' h

/-- Every sort is below its own kind top. -/
public theorem self_le_kindTop {S : Type u} [PartialOrder S]
    (hTop : HasKindTop S) (s : S) : s ≤ kindTop hTop s :=
  le_kindTop_of_sameKind hTop (sameKind_refl s)

/-- Sorts in the same connected component have the same kind top. -/
public theorem kindTop_eq_of_sameKind {S : Type u} [PartialOrder S]
    (hTop : HasKindTop S) {s₁ s₂ : S} (h : SameKind s₁ s₂) :
    kindTop hTop s₁ = kindTop hTop s₂ := by
  apply isKindTop_unique (isKindTop_kindTop hTop s₁)
  refine ⟨sameKind_trans h (sameKind_kindTop hTop s₂), fun s' hs' ↦ ?_⟩
  exact le_kindTop_of_sameKind hTop (sameKind_trans (sameKind_symm h) hs')

/-- `kindTop` is idempotent. -/
@[simp]
public theorem kindTop_kindTop {S : Type u} [PartialOrder S]
    (hTop : HasKindTop S) (s : S) :
    kindTop hTop (kindTop hTop s) = kindTop hTop s :=
  (kindTop_eq_of_sameKind hTop (sameKind_kindTop hTop s)).symm

/-- A sort `s` is isolated in `(S, ≤)` when it has no strict subsort or supersort, i.e., it does
not participate in the strict subsort relation (`main.tex`, Definition `def:translation`(i)). -/
@[expose]
public def IsIsolatedSort {S : Type u} [PartialOrder S] (s : S) : Prop :=
  ∀ s' : S, (s' ≤ s ∨ s ≤ s') → s' = s

private theorem sameKind_eq_of_isIsolatedSort {S : Type u} [PartialOrder S] {x y : S}
    (h : SameKind x y) :
    (IsIsolatedSort x → y = x) ∧ (IsIsolatedSort y → x = y) := by
  induction h with
  | rel a b hab =>
    exact ⟨fun ha ↦ ha b (Or.inr hab), fun hb ↦ hb a (Or.inl hab)⟩
  | refl a => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | symm a b _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨fun ha ↦ ?_, fun hc ↦ ?_⟩
    · have hba : b = a := ih₁.1 ha
      exact (ih₂.1 (hba ▸ ha)).trans hba
    · have hbc : b = c := ih₂.2 hc
      exact (ih₁.2 (hbc ▸ hc)).trans hbc

/-- An isolated sort is its own kind top. -/
public theorem isKindTop_of_isIsolatedSort {S : Type u} [PartialOrder S] {s : S}
    (hIso : IsIsolatedSort s) : IsKindTop s s :=
  ⟨sameKind_refl s, fun _ hs' ↦ le_of_eq ((sameKind_eq_of_isIsolatedSort hs').1 hIso)⟩

/-! ### Order-sorted signatures and strictly sensible overloading -/

/-- An operator declaration `name : dom → cod` in an order-sorted signature. -/
@[ext]
public structure OpDecl (S : Type u) (Op : Type v) where
  /-- Operator symbol identifier (shared across overloaded declarations). -/
  name : Op
  /-- List of argument sorts `s₁, …, sₙ`. -/
  dom : List S
  /-- Result (target) sort `s`. -/
  cod : S

/-- An order-sorted signature `Σ = (K, F, S)` over a poset of sorts `(S, ≤)`, specified by its
set of operator declarations `ops`. -/
@[ext]
public structure OSSignature (S : Type u) (Op : Type v) [PartialOrder S] where
  /-- The set `F` of operator declarations of `Σ`. -/
  ops : Set (OpDecl S Op)

/-- Two overloaded operator declarations are *argument compatible* (`ac(f, f')`) iff they share
the same symbol name and arity and their argument sorts are pairwise in the same connected
component of `(S, ≤)` (`main.tex`, Definition `def:strong_sensible`). -/
@[expose]
public def ArgCompatible {S : Type u} {Op : Type v} [PartialOrder S]
    (f f' : OpDecl S Op) : Prop :=
  f.name = f'.name ∧ List.Forall₂ SameKind f.dom f'.dom

private theorem forall₂_refl_of {α : Type*} {R : α → α → Prop} (hR : ∀ a, R a a) :
    ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (hR a) (forall₂_refl_of hR l)

private theorem forall₂_sameKind_trans {S : Type u} [PartialOrder S] :
    ∀ {l₁ l₂ l₃ : List S},
      List.Forall₂ SameKind l₁ l₂ → List.Forall₂ SameKind l₂ l₃ → List.Forall₂ SameKind l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hab ht₁, .cons hbc ht₂ =>
    .cons (sameKind_trans hab hbc) (forall₂_sameKind_trans ht₁ ht₂)

/-- `ArgCompatible` is reflexive. -/
@[refl]
public theorem argCompatible_refl {S : Type u} {Op : Type v} [PartialOrder S]
    (f : OpDecl S Op) : ArgCompatible f f :=
  ⟨rfl, forall₂_refl_of sameKind_refl f.dom⟩

/-- `ArgCompatible` is symmetric. -/
@[symm]
public theorem argCompatible_symm {S : Type u} {Op : Type v} [PartialOrder S]
    {f f' : OpDecl S Op} (h : ArgCompatible f f') : ArgCompatible f' f :=
  ⟨h.1.symm, h.2.flip.imp fun _ _ hs ↦ sameKind_symm hs⟩

/-- `ArgCompatible` is transitive. -/
public theorem argCompatible_trans {S : Type u} {Op : Type v} [PartialOrder S]
    {f₁ f₂ f₃ : OpDecl S Op} (h₁ : ArgCompatible f₁ f₂) (h₂ : ArgCompatible f₂ f₃) :
    ArgCompatible f₁ f₃ :=
  ⟨h₁.1.trans h₂.1, forall₂_sameKind_trans h₁.2 h₂.2⟩

/-- Pointwise `≤` on domains with matching operator name implies `ArgCompatible`. -/
public theorem argCompatible_of_dom_le {S : Type u} {Op : Type v} [PartialOrder S]
    {f f' : OpDecl S Op} (hname : f.name = f'.name)
    (hdom : List.Forall₂ (· ≤ ·) f.dom f'.dom) : ArgCompatible f f' :=
  ⟨hname, hdom.imp fun _ _ h ↦ sameKind_of_le h⟩

/-- A signature `sig` is *strongly sensible* iff argument-compatible declarations in `sig` have
the same target sort (`main.tex`, Definition `def:strong_sensible`). -/
@[expose]
public def OSSignature.StronglySensible {S : Type u} {Op : Type v} [PartialOrder S]
    (sig : OSSignature S Op) : Prop :=
  ∀ f ∈ sig.ops, ∀ f' ∈ sig.ops, ArgCompatible f f' → f.cod = f'.cod

/-- A signature `sig` is *maximal argument-bounding* iff every declaration `f ∈ sig` has a
compatible representative `f'' ∈ sig` whose domain sorts bound those of all declarations
argument-compatible with `f` (`main.tex`, Definition `def:maxiam_argument_bounding`). -/
@[expose]
public def OSSignature.MaximalArgBounding {S : Type u} {Op : Type v} [PartialOrder S]
    (sig : OSSignature S Op) : Prop :=
  ∀ f ∈ sig.ops, ∃ f'' ∈ sig.ops, ArgCompatible f f'' ∧
    ∀ f' ∈ sig.ops, ArgCompatible f f' → List.Forall₂ (· ≤ ·) f'.dom f''.dom

/-- A signature `sig` is *strictly sensible* iff it is both strongly sensible and maximal
argument-bounding (`main.tex`, Section `sec:strictly_sensible`). -/
public structure OSSignature.StrictlySensible {S : Type u} {Op : Type v} [PartialOrder S]
    (sig : OSSignature S Op) : Prop where
  /-- Argument-compatible declarations have identical target sorts. -/
  stronglySensible : sig.StronglySensible
  /-- Every declaration has a compatible maximal argument-bounding representative. -/
  maximalArgBounding : sig.MaximalArgBounding

private theorem list_eq_of_forall₂_le {S : Type u} [PartialOrder S] :
    ∀ {l₁ l₂ : List S},
      List.Forall₂ (· ≤ ·) l₁ l₂ → List.Forall₂ (· ≤ ·) l₂ l₁ → l₁ = l₂
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => by
    rw [le_antisymm h₁ h₂, list_eq_of_forall₂_le t₁ t₂]

/-- Every argument-compatibility class in a strictly sensible signature has a unique maximal
representative `f*` (`main.tex`, Section `sec:strictly_sensible` and proof of Theorem
`theo:correquality`). -/
public theorem OSSignature.existsUnique_maxRep {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    ∃! fStar : OpDecl S Op, fStar ∈ sig.ops ∧ ArgCompatible f fStar ∧
      ∀ f' ∈ sig.ops, ArgCompatible f f' → List.Forall₂ (· ≤ ·) f'.dom fStar.dom := by
  obtain ⟨fStar, hfStar, hac, hmax⟩ := hSS.maximalArgBounding f hf
  refine ⟨fStar, ⟨hfStar, hac, hmax⟩, fun g ⟨hg, hgac, hgmax⟩ ↦ ?_⟩
  have h1 : List.Forall₂ (· ≤ ·) g.dom fStar.dom := hmax g hg hgac
  have h2 : List.Forall₂ (· ≤ ·) fStar.dom g.dom := hgmax fStar hfStar hac
  have hdom : g.dom = fStar.dom := list_eq_of_forall₂_le h1 h2
  have hname : g.name = fStar.name := hgac.1.symm.trans hac.1
  have hcod : g.cod = fStar.cod :=
    hSS.stronglySensible g hg fStar hfStar (argCompatible_trans (argCompatible_symm hgac) hac)
  exact OpDecl.ext hname hdom hcod

/-- The unique maximal representative `f*` of `[f]_ac` in a strictly sensible signature. -/
public noncomputable def OSSignature.maxRep {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    OpDecl S Op :=
  (OSSignature.existsUnique_maxRep hSS hf).choose

/-- `sig.maxRep hSS hf` belongs to `sig.ops`. -/
public theorem OSSignature.maxRep_mem {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    sig.maxRep hSS hf ∈ sig.ops :=
  (OSSignature.existsUnique_maxRep hSS hf).choose_spec.1.1

/-- `sig.maxRep hSS hf` is argument-compatible with `f`. -/
public theorem OSSignature.maxRep_argCompatible {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    ArgCompatible f (sig.maxRep hSS hf) :=
  (OSSignature.existsUnique_maxRep hSS hf).choose_spec.1.2.1

/-- `sig.maxRep hSS hf` bounds the argument sorts of every declaration compatible with `f`. -/
public theorem OSSignature.maxRep_dom_ge {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops)
    {f' : OpDecl S Op} (hf' : f' ∈ sig.ops) (hac : ArgCompatible f f') :
    List.Forall₂ (· ≤ ·) f'.dom (sig.maxRep hSS hf).dom :=
  (OSSignature.existsUnique_maxRep hSS hf).choose_spec.1.2.2 f' hf' hac

/-- The argument sorts of `f` are bounded by those of `sig.maxRep hSS hf`. -/
public theorem OSSignature.dom_le_maxRep {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    List.Forall₂ (· ≤ ·) f.dom (sig.maxRep hSS hf).dom :=
  sig.maxRep_dom_ge hSS hf hf (argCompatible_refl f)

/-- `sig.maxRep hSS hf` has the same operator name as `f`. -/
public theorem OSSignature.maxRep_name {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    (sig.maxRep hSS hf).name = f.name :=
  (sig.maxRep_argCompatible hSS hf).1.symm

/-- `sig.maxRep hSS hf` has the same target sort as `f`. -/
public theorem OSSignature.maxRep_cod {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    (sig.maxRep hSS hf).cod = f.cod :=
  (hSS.stronglySensible f hf (sig.maxRep hSS hf) (sig.maxRep_mem hSS hf)
    (sig.maxRep_argCompatible hSS hf)).symm

/-- Argument-compatible declarations share the exact same maximal representative. -/
public theorem OSSignature.maxRep_eq_of_argCompatible {S : Type u} {Op : Type v}
    [PartialOrder S] {sig : OSSignature S Op} (hSS : sig.StrictlySensible)
    {f₁ f₂ : OpDecl S Op} (hf₁ : f₁ ∈ sig.ops) (hf₂ : f₂ ∈ sig.ops)
    (hac : ArgCompatible f₁ f₂) :
    sig.maxRep hSS hf₁ = sig.maxRep hSS hf₂ := by
  apply (OSSignature.existsUnique_maxRep hSS hf₁).unique
    (OSSignature.existsUnique_maxRep hSS hf₁).choose_spec.1
  refine ⟨sig.maxRep_mem hSS hf₂, argCompatible_trans hac (sig.maxRep_argCompatible hSS hf₂), ?_⟩
  intro f' hf' hf'ac
  exact sig.maxRep_dom_ge hSS hf₂ hf' (argCompatible_trans (argCompatible_symm hac) hf'ac)

/-- Taking the maximal representative is idempotent. -/
public theorem OSSignature.maxRep_idem {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    sig.maxRep hSS (sig.maxRep_mem hSS hf) = sig.maxRep hSS hf :=
  (sig.maxRep_eq_of_argCompatible hSS hf (sig.maxRep_mem hSS hf)
    (sig.maxRep_argCompatible hSS hf)).symm

/-- Witness that `d` is the maximal representative of its compatibility class in `sig`. -/
public structure OSSignature.IsMaxRep {S : Type u} {Op : Type v} [PartialOrder S]
    (sig : OSSignature S Op) (d : OpDecl S Op) : Prop where
  /-- `d` belongs to `sig.ops`. -/
  mem : d ∈ sig.ops
  /-- `d` bounds the domain sorts of every declaration compatible with `d`. -/
  dom_ge : ∀ f' ∈ sig.ops, ArgCompatible d f' → List.Forall₂ (· ≤ ·) f'.dom d.dom

/-- `sig.maxRep hSS hf` satisfies `sig.IsMaxRep`. -/
public theorem OSSignature.isMaxRep_maxRep {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {f : OpDecl S Op} (hf : f ∈ sig.ops) :
    sig.IsMaxRep (sig.maxRep hSS hf) :=
  ⟨sig.maxRep_mem hSS hf, fun _ hg hac ↦
    sig.maxRep_dom_ge hSS hf hg (argCompatible_trans (sig.maxRep_argCompatible hSS hf) hac)⟩

/-- If `d` is already a maximal representative, `sig.maxRep hSS hd.mem = d`. -/
public theorem OSSignature.maxRep_of_isMaxRep {S : Type u} {Op : Type v} [PartialOrder S]
    {sig : OSSignature S Op} (hSS : sig.StrictlySensible) {d : OpDecl S Op}
    (hd : sig.IsMaxRep d) :
    sig.maxRep hSS hd.mem = d := by
  apply (OSSignature.existsUnique_maxRep hSS hd.mem).unique
    (OSSignature.existsUnique_maxRep hSS hd.mem).choose_spec.1
  exact ⟨hd.mem, argCompatible_refl d, hd.dom_ge⟩

/-! ### Order-sorted terms, substitutions, and unique least sorts -/

/-- Untyped term trees over operator names `Op` and variables `V`. Well-sortedness relative to
an order-sorted signature `sig` is given by `RawTerm.HasSort`. -/
public inductive RawTerm (Op : Type v) (V : Type w) : Type (max v w) where
  /-- A variable `x ∈ V`. -/
  | var (x : V) : RawTerm Op V
  /-- An operator application `op(t₁, …, tₙ)`. -/
  | app (op : Op) (args : List (RawTerm Op V)) : RawTerm Op V

private theorem list_le_sum_of_mem : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.sum
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | hmem
    · omega
    · have := list_le_sum_of_mem hmem; omega

/-- Term size (number of nodes / constructor and variable occurrences), used for structural
induction on nested lists of subterms. -/
public def RawTerm.size {Op : Type v} {V : Type w} : RawTerm Op V → ℕ
  | .var _ => 1
  | .app _ args => 1 + (args.map RawTerm.size).sum

/-- Size of a variable is `1`. -/
@[simp]
public theorem RawTerm.size_var {Op : Type v} {V : Type w} (x : V) :
    (RawTerm.var (Op := Op) x).size = 1 := by
  simp only [RawTerm.size]

/-- Size of an operator application. -/
@[simp]
public theorem RawTerm.size_app {Op : Type v} {V : Type w} (op : Op)
    (args : List (RawTerm Op V)) :
    (RawTerm.app op args).size = 1 + (args.map RawTerm.size).sum := by
  simp only [RawTerm.size]

/-- Every child of an application has strictly smaller `RawTerm.size`. -/
public theorem RawTerm.size_lt_app {Op : Type v} {V : Type w} {op : Op}
    {args : List (RawTerm Op V)} {a : RawTerm Op V} (ha : a ∈ args) :
    a.size < (RawTerm.app op args).size := by
  have hle : a.size ≤ (args.map RawTerm.size).sum :=
    list_le_sum_of_mem (List.mem_map_of_mem ha)
  rw [RawTerm.size_app]
  omega

/-- Structural induction principle for `RawTerm`. -/
public theorem RawTerm.ind {Op : Type v} {V : Type w} {P : RawTerm Op V → Prop}
    (hvar : ∀ x, P (.var x))
    (happ : ∀ op args, (∀ a ∈ args, P a) → P (.app op args)) :
    ∀ t, P t := by
  intro t
  have hwf : WellFounded (fun a b : RawTerm Op V ↦ a.size < b.size) :=
    InvImage.wf RawTerm.size Nat.lt_wfRel.wf
  refine hwf.induction t ?_
  intro u ih
  cases u with
  | var x => exact hvar x
  | app op args => exact happ op args fun a ha ↦ ih a (RawTerm.size_lt_app ha)

/-- Simultaneous substitution `t[θ]` on raw terms. -/
public def RawTerm.subst {Op : Type v} {V : Type w} {W : Type w'}
    (θ : V → RawTerm Op W) : RawTerm Op V → RawTerm Op W
  | .var x => θ x
  | .app op args => .app op (args.map (RawTerm.subst θ))

/-- Substitution on a variable. -/
@[simp]
public theorem RawTerm.subst_var_apply {Op : Type v} {V : Type w} {W : Type w'}
    (θ : V → RawTerm Op W) (x : V) :
    (RawTerm.var x).subst θ = θ x := by
  simp only [RawTerm.subst]

/-- Substitution on an operator application. -/
@[simp]
public theorem RawTerm.subst_app_apply {Op : Type v} {V : Type w} {W : Type w'}
    (θ : V → RawTerm Op W) (op : Op) (args : List (RawTerm Op V)) :
    (RawTerm.app op args).subst θ = .app op (args.map (RawTerm.subst θ)) := by
  simp only [RawTerm.subst]

/-- Substituting `.var` is the identity. -/
@[simp]
public theorem RawTerm.subst_var {Op : Type v} {V : Type w} (t : RawTerm Op V) :
    t.subst RawTerm.var = t := by
  refine RawTerm.ind (P := fun t ↦ t.subst RawTerm.var = t)
    (fun x ↦ RawTerm.subst_var_apply RawTerm.var x) ?_ t
  intro op args ih
  rw [RawTerm.subst_app_apply]
  congr 1
  exact (List.map_congr_left (g := id) ih).trans (List.map_id args)

/-- Composition of simultaneous substitutions. -/
public theorem RawTerm.subst_comp {Op : Type v} {V : Type w} {W : Type w'} {U : Type*}
    (θ₁ : V → RawTerm Op W) (θ₂ : W → RawTerm Op U) (t : RawTerm Op V) :
    (t.subst θ₁).subst θ₂ = t.subst (fun x ↦ (θ₁ x).subst θ₂) := by
  refine RawTerm.ind
    (P := fun t ↦ (t.subst θ₁).subst θ₂ = t.subst (fun x ↦ (θ₁ x).subst θ₂))
    (fun x ↦ by rw [RawTerm.subst_var_apply, RawTerm.subst_var_apply]) ?_ t
  intro op args ih
  rw [RawTerm.subst_app_apply, RawTerm.subst_app_apply, RawTerm.subst_app_apply, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact ih a ha

/-- Lift a ground term (`V = Empty`) into any variable context `W`. -/
public def RawTerm.liftGround {Op : Type v} {W : Type w} :
    RawTerm Op Empty → RawTerm Op W :=
  RawTerm.subst Empty.elim

/-- `RawTerm.liftGround` acts as empty-context substitution. -/
public theorem RawTerm.liftGround_eq_subst {Op : Type v} {W : Type w} (e : RawTerm Op Empty) :
    e.liftGround (W := W) = e.subst Empty.elim := by rfl

/-- Lifting a ground application maps over its arguments. -/
@[simp]
public theorem RawTerm.liftGround_app {Op : Type v} {W : Type w}
    (op : Op) (args : List (RawTerm Op Empty)) :
    (RawTerm.app op args).liftGround (W := W) = .app op (args.map RawTerm.liftGround) := by
  simp only [RawTerm.liftGround, RawTerm.subst_app_apply]

/-- Substituting into a lifted ground term leaves it unchanged. -/
@[simp]
public theorem RawTerm.subst_liftGround {Op : Type v} {V : Type w} {W : Type w'}
    (θ : V → RawTerm Op W) (e : RawTerm Op Empty) :
    (e.liftGround (W := V)).subst θ = e.liftGround := by
  rw [RawTerm.liftGround, RawTerm.subst_comp]
  congr 1
  funext x
  exact x.elim

/-- `RawTerm.HasSort sig varSort t s` expresses `t ∈ T_{Σ, s}(X)`, i.e., `t` is a well-sorted
order-sorted term of sort `s` under variable sort assignment `varSort`. -/
public inductive RawTerm.HasSort {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (sig : OSSignature S Op) (varSort : V → S) : RawTerm Op V → S → Prop where
  | var {x : V} {s : S} (h : varSort x ≤ s) : HasSort sig varSort (.var x) s
  | app {d : OpDecl S Op} (hd : d ∈ sig.ops) {args : List (RawTerm Op V)}
      (hargs : List.Forall₂ (HasSort sig varSort) args d.dom) {s : S} (hcod : d.cod ≤ s) :
      HasSort sig varSort (.app d.name args) s

/-- Subsort monotonicity: a term of sort `s` also has any supersort `s' ≥ s`. -/
public theorem RawTerm.HasSort.mono {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    {sig : OSSignature S Op} {varSort : V → S} {t : RawTerm Op V} {s s' : S}
    (ht : t.HasSort sig varSort s) (hle : s ≤ s') : t.HasSort sig varSort s' := by
  cases ht with
  | var h => exact .var (le_trans h hle)
  | app hd hargs hcod => exact .app hd hargs (le_trans hcod hle)

/-- Monotonicity of `HasSort` under subsignature inclusion `Ω ⊆ Σ`. -/
public theorem RawTerm.HasSort.of_subsig {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {ctors sig : OSSignature S Op} (hsub : ctors.ops ⊆ sig.ops)
    {varSort : V → S} {t : RawTerm Op V} {s : S}
    (ht : t.HasSort ctors varSort s) : t.HasSort sig varSort s := by
  revert s ht
  refine RawTerm.ind
    (P := fun t ↦ ∀ {s}, t.HasSort ctors varSort s → t.HasSort sig varSort s)
    (fun x s ht ↦ ?_) (fun op args ih s ht ↦ ?_) t
  · cases ht with
    | var h => exact .var h
  · cases ht with
    | app hd hargs hcod =>
      refine .app (hsub hd) ?_ hcod
      have hmap : ∀ {as : List (RawTerm Op V)} {ds : List S},
          (∀ a ∈ as, ∀ {sa}, a.HasSort ctors varSort sa → a.HasSort sig varSort sa) →
          List.Forall₂ (RawTerm.HasSort ctors varSort) as ds →
          List.Forall₂ (RawTerm.HasSort sig varSort) as ds := by
        intro as ds hih h
        induction h with
        | nil => exact .nil
        | cons ha _ ih' =>
          exact .cons (hih _ (by simp) ha) (ih' fun b hb ↦ hih b (by simp [hb]))
      exact hmap ih hargs

/-- Sort-preserving substitutions preserve `HasSort`. -/
public theorem RawTerm.HasSort.subst {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {sig : OSSignature S Op} {varSortV : V → S} {varSortW : W → S}
    {θ : V → RawTerm Op W} (hθ : ∀ x, (θ x).HasSort sig varSortW (varSortV x))
    {t : RawTerm Op V} {s : S} (ht : t.HasSort sig varSortV s) :
    (t.subst θ).HasSort sig varSortW s := by
  revert s ht
  refine RawTerm.ind
    (P := fun t ↦ ∀ {s}, t.HasSort sig varSortV s → (t.subst θ).HasSort sig varSortW s)
    (fun x s ht ↦ ?_) (fun op args ih s ht ↦ ?_) t
  · cases ht with
    | var h => rw [RawTerm.subst_var_apply]; exact (hθ x).mono h
  · cases ht with
    | app hd hargs hcod =>
      rw [RawTerm.subst_app_apply]
      refine .app hd ?_ hcod
      rw [List.forall₂_map_left_iff]
      have hmap : ∀ {as : List (RawTerm Op V)} {ds : List S},
          (∀ a ∈ as, ∀ {sa}, a.HasSort sig varSortV sa → (a.subst θ).HasSort sig varSortW sa) →
          List.Forall₂ (RawTerm.HasSort sig varSortV) as ds →
          List.Forall₂ (fun a sa ↦ (a.subst θ).HasSort sig varSortW sa) as ds := by
        intro as ds hih h
        induction h with
        | nil => exact .nil
        | cons ha _ ih' =>
          exact .cons (hih _ (by simp) ha) (ih' fun b hb ↦ hih b (by simp [hb]))
      exact hmap ih hargs

/-- Ground term lifting preserves `HasSort`. -/
public theorem RawTerm.HasSort.liftGround {S : Type u} {Op : Type v} {W : Type w}
    [PartialOrder S] {sig : OSSignature S Op} {varSortW : W → S}
    {t : RawTerm Op Empty} {s : S} (ht : t.HasSort sig Empty.elim s) :
    t.liftGround.HasSort sig varSortW s :=
  ht.subst (fun x ↦ x.elim)

/-- Every well-sorted term over a strongly sensible signature has a unique least sort. -/
public theorem RawTerm.HasSort.existsUnique_leastSort {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {t : RawTerm Op V} {s₀ : S} (ht : t.HasSort sig varSort s₀) :
    ∃! sMin : S, t.HasSort sig varSort sMin ∧ ∀ s, t.HasSort sig varSort s → sMin ≤ s := by
  revert s₀ ht
  refine RawTerm.ind
    (P := fun t ↦ ∀ {s₀}, t.HasSort sig varSort s₀ →
      ∃! sMin : S, t.HasSort sig varSort sMin ∧ ∀ s, t.HasSort sig varSort s → sMin ≤ s)
    (fun x s₀ _ ↦ ?_) (fun op args ih s₀ ht ↦ ?_) t
  · refine ⟨varSort x, ⟨.var (le_refl _), fun s hs ↦ ?_⟩, fun s' ⟨hs', hmin⟩ ↦ ?_⟩
    · cases hs with
      | var h => exact h
    · cases hs' with
      | var h => exact le_antisymm (hmin (varSort x) (.var (le_refl _))) h
  · cases ht with
    | @app d hd _ hargs _ _ =>
      have huniq : ∀ s, (RawTerm.app d.name args).HasSort sig varSort s → d.cod ≤ s := by
        intro s hs
        generalize heq : RawTerm.app d.name args = u at hs
        cases hs with
        | var => cases heq
        | @app d' hd' args' hargs' _ hcod' =>
          injection heq with hname hargsEq
          subst hargsEq
          have hcompat : ArgCompatible d d' := by
            refine ⟨hname, ?_⟩
            have hstep : ∀ {as : List (RawTerm Op V)} {ds₁ ds₂ : List S},
                (∀ a ∈ as, ∀ {s₀}, a.HasSort sig varSort s₀ →
                  ∃! sMin, a.HasSort sig varSort sMin ∧ ∀ s, a.HasSort sig varSort s → sMin ≤ s) →
                List.Forall₂ (RawTerm.HasSort sig varSort) as ds₁ →
                List.Forall₂ (RawTerm.HasSort sig varSort) as ds₂ →
                List.Forall₂ SameKind ds₁ ds₂ := by
              intro as ds₁ ds₂ hih h₁ h₂
              induction h₁ generalizing ds₂ with
              | nil => cases h₂; exact .nil
              | @cons a s₁ _ _ ha₁ _ ih' =>
                cases h₂ with
                | @cons _ s₂ _ _ ha₂ htl₂ =>
                  obtain ⟨r, ⟨_, hrmin⟩, _⟩ := hih a (by simp) ha₁
                  exact .cons
                    (sameKind_trans (sameKind_of_ge (hrmin s₁ ha₁)) (sameKind_of_le (hrmin s₂ ha₂)))
                    (ih' (fun b hb ↦ hih b (by simp [hb])) htl₂)
            exact hstep ih hargs hargs'
          exact (hStrong d hd d' hd' hcompat) ▸ hcod'
      refine ⟨d.cod, ⟨.app hd hargs (le_refl _), huniq⟩, fun s' ⟨hs', hmin⟩ ↦ ?_⟩
      exact le_antisymm (hmin d.cod (.app hd hargs (le_refl _))) (huniq s' hs')

/-- The unique least sort of a well-sorted term over a strongly sensible signature. -/
public noncomputable def RawTerm.leastSort {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {t : RawTerm Op V} (ht : ∃ s, t.HasSort sig varSort s) : S :=
  (ht.choose_spec.existsUnique_leastSort hStrong).choose

/-- `t` has sort `t.leastSort`. -/
public theorem RawTerm.hasSort_leastSort {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {t : RawTerm Op V} (ht : ∃ s, t.HasSort sig varSort s) :
    t.HasSort sig varSort (t.leastSort hStrong ht) :=
  (ht.choose_spec.existsUnique_leastSort hStrong).choose_spec.1.1

/-- `t.leastSort` is bounded by every sort `s` of `t`. -/
public theorem RawTerm.leastSort_le {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {t : RawTerm Op V} (ht : ∃ s, t.HasSort sig varSort s)
    {s : S} (hs : t.HasSort sig varSort s) :
    t.leastSort hStrong ht ≤ s :=
  (ht.choose_spec.existsUnique_leastSort hStrong).choose_spec.1.2 s hs

/-- Characterization of `leastSort`: any `sMin` that is a minimum sort of `t` equals `leastSort`. -/
public theorem RawTerm.leastSort_eq {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {t : RawTerm Op V} (ht : ∃ s, t.HasSort sig varSort s)
    {sMin : S} (hMin : t.HasSort sig varSort sMin)
    (hle : ∀ s, t.HasSort sig varSort s → sMin ≤ s) :
    t.leastSort hStrong ht = sMin :=
  (ht.choose_spec.existsUnique_leastSort hStrong).unique
    (ht.choose_spec.existsUnique_leastSort hStrong).choose_spec.1 ⟨hMin, hle⟩

/-- `HasSort` is characterized by `leastSort ≤ s`. -/
public theorem RawTerm.hasSort_iff_leastSort_le {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {t : RawTerm Op V} (ht : ∃ s, t.HasSort sig varSort s) {s : S} :
    t.HasSort sig varSort s ↔ t.leastSort hStrong ht ≤ s :=
  ⟨t.leastSort_le hStrong ht, fun h ↦ (t.hasSort_leastSort hStrong ht).mono h⟩

/-- The least sort of a variable `.var x` is `varSort x`. -/
public theorem RawTerm.leastSort_var {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} (x : V) (ht : ∃ s, (RawTerm.var (Op := Op) x).HasSort sig varSort s) :
    (RawTerm.var x).leastSort hStrong ht = varSort x := by
  apply RawTerm.leastSort_eq hStrong ht (.var (le_refl _))
  intro s hs
  cases hs with
  | var h => exact h

/-- The least sort of an operator application `.app d.name args` (typed via `d ∈ sig.ops`) is
`d.cod`. -/
public theorem RawTerm.leastSort_app {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {d : OpDecl S Op} (hd : d ∈ sig.ops) {args : List (RawTerm Op V)}
    (hargs : List.Forall₂ (RawTerm.HasSort sig varSort) args d.dom)
    (ht : ∃ s, (RawTerm.app d.name args).HasSort sig varSort s) :
    (RawTerm.app d.name args).leastSort hStrong ht = d.cod := by
  have hmem : (RawTerm.app d.name args).HasSort sig varSort d.cod := .app hd hargs (le_refl _)
  apply RawTerm.leastSort_eq hStrong ht hmem
  intro s hs
  generalize heq : RawTerm.app d.name args = u at hs
  cases hs with
  | var => cases heq
  | @app d' hd' args' hargs' _ hcod' =>
    injection heq with hname hargsEq
    subst hargsEq
    have hcompat : ArgCompatible d d' := by
      refine ⟨hname, ?_⟩
      have hstep : ∀ {as : List (RawTerm Op V)} {ds₁ ds₂ : List S},
          List.Forall₂ (RawTerm.HasSort sig varSort) as ds₁ →
          List.Forall₂ (RawTerm.HasSort sig varSort) as ds₂ →
          List.Forall₂ SameKind ds₁ ds₂ := by
        intro as ds₁ ds₂ h₁ h₂
        induction h₁ generalizing ds₂ with
        | nil => cases h₂; exact .nil
        | @cons a s₁ _ _ ha₁ _ ih =>
          cases h₂ with
          | @cons _ s₂ _ _ ha₂ htl₂ =>
            exact .cons
              (sameKind_trans (sameKind_of_ge (a.leastSort_le hStrong ⟨s₁, ha₁⟩ ha₁))
                (sameKind_of_le (a.leastSort_le hStrong ⟨s₁, ha₁⟩ ha₂)))
              (ih htl₂)
      exact hstep hargs hargs'
    exact (hStrong d hd d' hd' hcompat) ▸ hcod'

/-- In a strongly sensible signature, any sort-preserving substitution leaves the least sort of
a non-variable term unchanged. -/
public theorem RawTerm.leastSort_subst_app {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSortV : V → S} {varSortW : W → S} {θ : V → RawTerm Op W}
    (hθ : ∀ x, (θ x).HasSort sig varSortW (varSortV x))
    {op : Op} {args : List (RawTerm Op V)}
    (ht : ∃ s, (RawTerm.app op args).HasSort sig varSortV s)
    (ht' : ∃ s, ((RawTerm.app op args).subst θ).HasSort sig varSortW s) :
    ((RawTerm.app op args).subst θ).leastSort hStrong ht' =
      (RawTerm.app op args).leastSort hStrong ht := by
  have hex : ∃ d ∈ sig.ops, d.name = op ∧
      List.Forall₂ (RawTerm.HasSort sig varSortV) args d.dom := by
    obtain ⟨s, hs⟩ := ht
    generalize heq : RawTerm.app op args = u at hs
    cases hs with
    | var => cases heq
    | @app d hd args' hargs _ _ =>
      injection heq with hname hargsEq
      subst hargsEq
      exact ⟨d, hd, hname.symm, hargs⟩
  obtain ⟨d, hd, hname, hargs⟩ := hex
  subst hname
  have hargs' : List.Forall₂ (RawTerm.HasSort sig varSortW) (args.map (RawTerm.subst θ)) d.dom :=
    List.forall₂_map_left_iff.mpr (hargs.imp fun _ _ h ↦ h.subst hθ)
  rw [RawTerm.leastSort_app hStrong hd hargs ht]
  have ht'' : ∃ s', (RawTerm.app d.name (args.map (RawTerm.subst θ))).HasSort sig varSortW s' :=
    ⟨d.cod, .app hd hargs' (le_refl _)⟩
  have hEq := RawTerm.leastSort_app hStrong hd hargs' ht''
  simpa only [RawTerm.subst_app_apply] using hEq

/-- Any two sorts of the same well-sorted term lie in the same kind. -/
public theorem RawTerm.HasSort.sameKind {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {t : RawTerm Op V} {s₁ s₂ : S}
    (h₁ : t.HasSort sig varSort s₁) (h₂ : t.HasSort sig varSort s₂) :
    SameKind s₁ s₂ :=
  sameKind_trans (sameKind_of_ge (t.leastSort_le hStrong ⟨s₁, h₁⟩ h₁))
    (sameKind_of_le (t.leastSort_le hStrong ⟨s₁, h₁⟩ h₂))

/-- Any two declarations typing the same operator application in a strongly sensible signature
are argument-compatible. -/
public theorem RawTerm.argCompatible_of_app_hasSort {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    {varSort : V → S} {d₁ d₂ : OpDecl S Op} (hname : d₁.name = d₂.name)
    {args : List (RawTerm Op V)}
    (h₁ : List.Forall₂ (RawTerm.HasSort sig varSort) args d₁.dom)
    (h₂ : List.Forall₂ (RawTerm.HasSort sig varSort) args d₂.dom) :
    ArgCompatible d₁ d₂ := by
  refine ⟨hname, ?_⟩
  have hstep : ∀ {as : List (RawTerm Op V)} {ds₁ ds₂ : List S},
      List.Forall₂ (RawTerm.HasSort sig varSort) as ds₁ →
      List.Forall₂ (RawTerm.HasSort sig varSort) as ds₂ →
      List.Forall₂ SameKind ds₁ ds₂ := by
    intro as ds₁ ds₂ h₁' h₂'
    induction h₁' generalizing ds₂ with
    | nil => cases h₂'; exact .nil
    | cons ha₁ _ ih =>
      cases h₂' with
      | cons ha₂ htl₂ =>
        exact .cons (ha₁.sameKind hStrong ha₂) (ih htl₂)
  exact hstep h₁ h₂

/-! ### Equational theories, structural attributes, and membership axioms -/

/-- An unconditional order-sorted equation `l = r` over signature `sig` with variables in `V`. -/
public structure OSEquation (S : Type u) (Op : Type v) (V : Type w)
    [PartialOrder S] (sig : OSSignature S Op) where
  /-- Sort assignment for the variables appearing in the equation. -/
  varSort : V → S
  /-- Left-hand side term. -/
  lhs : RawTerm Op V
  /-- Right-hand side term. -/
  rhs : RawTerm Op V
  /-- A valid sort for `lhs`. -/
  lhsSort : S
  /-- A valid sort for `rhs`. -/
  rhsSort : S
  /-- Well-sortedness of `lhs`. -/
  lhs_hasSort : lhs.HasSort sig varSort lhsSort
  /-- Well-sortedness of `rhs`. -/
  rhs_hasSort : rhs.HasSort sig varSort rhsSort
  /-- Both sides belong to the same connected component (kind). -/
  sameKind : SameKind lhsSort rhsSort

/-- Structural attributes `A` (`assoc`, `comm`, `id: e`) attached to homogeneous binary maximal
operator declarations `f* : s × s → s` (`main.tex`, Definition `def:translation`(ii)). -/
public inductive StructAttr {S : Type u} {Op : Type v} [PartialOrder S]
    (sig : OSSignature S Op) : Type (max u v) where
  /-- Associativity `f(f(x, y), z) = f(x, f(y, z))` on `f : s × s → s`. -/
  | assoc (d : OpDecl S Op) (hd : sig.IsMaxRep d) (s : S)
      (hdom : d.dom = [s, s]) (hcod : d.cod = s)
  /-- Commutativity `f(x, y) = f(y, x)` on `f : s × s → s`. -/
  | comm (d : OpDecl S Op) (hd : sig.IsMaxRep d) (s : S)
      (hdom : d.dom = [s, s]) (hcod : d.cod = s)
  /-- Two-sided identity `f(e, x) = x` and `f(x, e) = x` on `f : s × s → s`. -/
  | id (d : OpDecl S Op) (hd : sig.IsMaxRep d) (s : S)
      (hdom : d.dom = [s, s]) (hcod : d.cod = s)
      (e : RawTerm Op Empty) (he : e.HasSort sig Empty.elim s)

/-- An atomic condition appearing in a conditional membership axiom `t : s if P`. -/
public inductive OSMemCond {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (sig : OSSignature S Op) (varSort : V → S) : Type (max u v w) where
  /-- Equational condition `u = v` (in the same kind). -/
  | eq (u v : RawTerm Op V) (s₁ s₂ : S)
      (hu : u.HasSort sig varSort s₁) (hv : v.HasSort sig varSort s₂) (hkind : SameKind s₁ s₂)
  /-- Membership condition `u : s'`. -/
  | mem (u : RawTerm Op V) (su s' : S)
      (hu : u.HasSort sig varSort su) (hkind : SameKind su s')

/-- A membership axiom `t : s` (when `conds = []`) or conditional membership axiom
`t : s if P` (`main.tex`, Definition `def:translation`(v)). -/
public structure OSMembership (S : Type u) (Op : Type v) (V : Type w)
    [PartialOrder S] (sig : OSSignature S Op) where
  /-- Sort assignment for the variables appearing in the membership axiom. -/
  varSort : V → S
  /-- Subject term `t`. -/
  term : RawTerm Op V
  /-- A valid sort witnessing `t`'s kind. -/
  termSort : S
  /-- Target membership sort `s`. -/
  targetSort : S
  /-- Well-sortedness of `t`. -/
  term_hasSort : term.HasSort sig varSort termSort
  /-- `t` and `targetSort` lie in the same kind. -/
  sameKind : SameKind termSort targetSort
  /-- Conjunctive list of conditions `P` (empty for unconditional memberships). -/
  conds : List (OSMemCond sig varSort)

/-- A membership equational theory `ℰ = (Σ, E ∪ A)` together with a constructor subsignature
`Ω ⊆ Σ` and membership axioms `M` (`main.tex`, Sections 2.1 and 3.2). -/
public structure OSTheory (S : Type u) (Op : Type v) (V : Type w) [PartialOrder S] where
  /-- The order-sorted signature `Σ`. -/
  sig : OSSignature S Op
  /-- The constructor subsignature `Ω ⊆ Σ`. -/
  ctors : OSSignature S Op
  /-- Every constructor declaration belongs to `Σ`. -/
  ctors_sub : ctors.ops ⊆ sig.ops
  /-- Functional equations `E`. -/
  eqs : Set (OSEquation S Op V sig)
  /-- Structural attributes `A` (`assoc`, `comm`, `id: e`). -/
  attrs : Set (StructAttr sig)
  /-- Membership axioms `M`. -/
  memberships : Set (OSMembership S Op V sig)

/-! ### Order-sorted equational provability `=_ℰ` -/

/-- Order-sorted equational provability `t =_ℰ u` over `T = (Σ, E ∪ A)` in variable context
`varSort : W → S` (`main.tex`, Section 2.1 and proof of Theorem `theo:correquality`).
Congruence replaces one argument position at a time; multi-argument congruence is derived in
`OSEqProvable.congList`. -/
public inductive OSEqProvable {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (varSort : W → S) :
    RawTerm Op W → RawTerm Op W → Prop where
  | refl {t : RawTerm Op W} {s : S} (ht : t.HasSort T.sig varSort s) :
      OSEqProvable T varSort t t
  | symm {t u : RawTerm Op W} (h : OSEqProvable T varSort t u) :
      OSEqProvable T varSort u t
  | trans {t u v : RawTerm Op W}
      (h₁ : OSEqProvable T varSort t u) (h₂ : OSEqProvable T varSort u v) :
      OSEqProvable T varSort t v
  | cong {d : OpDecl S Op} (hd : d ∈ T.sig.ops)
      {pre post : List (RawTerm Op W)} {a a' : RawTerm Op W}
      (h₁ : List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ a :: post) d.dom)
      (h₂ : List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ a' :: post) d.dom)
      (heq : OSEqProvable T varSort a a') :
      OSEqProvable T varSort (.app d.name (pre ++ a :: post)) (.app d.name (pre ++ a' :: post))
  | instEq {eq : OSEquation S Op V T.sig} (heq : eq ∈ T.eqs)
      (θ : V → RawTerm Op W)
      (hθ : ∀ x, (θ x).HasSort T.sig varSort (eq.varSort x)) :
      OSEqProvable T varSort (eq.lhs.subst θ) (eq.rhs.subst θ)
  | assoc {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      (ha : StructAttr.assoc d hd s hdom hcod ∈ T.attrs)
      {t₁ t₂ t₃ : RawTerm Op W}
      (h₁ : t₁.HasSort T.sig varSort s) (h₂ : t₂.HasSort T.sig varSort s)
      (h₃ : t₃.HasSort T.sig varSort s) :
      OSEqProvable T varSort
        (.app d.name [.app d.name [t₁, t₂], t₃])
        (.app d.name [t₁, .app d.name [t₂, t₃]])
  | comm {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      (ha : StructAttr.comm d hd s hdom hcod ∈ T.attrs)
      {t₁ t₂ : RawTerm Op W}
      (h₁ : t₁.HasSort T.sig varSort s) (h₂ : t₂.HasSort T.sig varSort s) :
      OSEqProvable T varSort (.app d.name [t₁, t₂]) (.app d.name [t₂, t₁])
  | idLeft {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      {e : RawTerm Op Empty} {he : e.HasSort T.sig Empty.elim s}
      (ha : StructAttr.id d hd s hdom hcod e he ∈ T.attrs)
      {t : RawTerm Op W} (ht : t.HasSort T.sig varSort s) :
      OSEqProvable T varSort (.app d.name [e.liftGround, t]) t
  | idRight {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      {e : RawTerm Op Empty} {he : e.HasSort T.sig Empty.elim s}
      (ha : StructAttr.id d hd s hdom hcod e he ∈ T.attrs)
      {t : RawTerm Op W} (ht : t.HasSort T.sig varSort s) :
      OSEqProvable T varSort (.app d.name [t, e.liftGround]) t

private theorem forall₂_append_of {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)
  | [], _, [], _, .nil, h₂ => h₂
  | _ :: _, _, _ :: _, _, .cons ha h₁, h₂ => .cons ha (forall₂_append_of h₁ h₂)

private theorem forall₂_replace_head {α β : Type*} {R : α → β → Prop} :
    ∀ {pre l₁ l₂ : List α} {a b : α} {ds : List β},
      List.Forall₂ R (pre ++ a :: l₁) ds →
      List.Forall₂ R (pre ++ b :: l₂) ds →
      List.Forall₂ R (pre ++ b :: l₁) ds
  | [], _, _, _, _, _ :: _, .cons _ ht₁, .cons hb _ => .cons hb ht₁
  | _ :: _, _, _, _, _, _ :: _, .cons hp ht₁, .cons _ ht₂ =>
    .cons hp (forall₂_replace_head ht₁ ht₂)

/-- Multi-argument congruence for `OSEqProvable`. -/
public theorem OSEqProvable.congList {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {varSort : W → S}
    {d : OpDecl S Op} (hd : d ∈ T.sig.ops)
    {args₁ args₂ : List (RawTerm Op W)}
    (h₁ : List.Forall₂ (RawTerm.HasSort T.sig varSort) args₁ d.dom)
    (h₂ : List.Forall₂ (RawTerm.HasSort T.sig varSort) args₂ d.dom)
    (heq : List.Forall₂ (OSEqProvable T varSort) args₁ args₂) :
    OSEqProvable T varSort (.app d.name args₁) (.app d.name args₂) := by
  have hgen : ∀ (pre l₁ l₂ : List (RawTerm Op W)),
      List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ l₁) d.dom →
      List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ l₂) d.dom →
      List.Forall₂ (OSEqProvable T varSort) l₁ l₂ →
      OSEqProvable T varSort (.app d.name (pre ++ l₁)) (.app d.name (pre ++ l₂)) := by
    intro pre l₁ l₂ hl₁ hl₂ hrel
    induction hrel generalizing pre with
    | nil => exact .refl (.app hd hl₁ (le_refl _))
    | @cons a b as bs hab _ ih =>
      have hmid : List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ b :: as) d.dom :=
        forall₂_replace_head hl₁ hl₂
      have hstep₁ : OSEqProvable T varSort
          (.app d.name (pre ++ a :: as)) (.app d.name (pre ++ b :: as)) :=
        .cong hd hl₁ hmid hab
      have hstep₂ : OSEqProvable T varSort
          (.app d.name (pre ++ b :: as)) (.app d.name (pre ++ b :: bs)) := by
        simpa [List.append_assoc] using ih (pre ++ [b])
          (by simpa [List.append_assoc] using hmid)
          (by simpa [List.append_assoc] using hl₂)
      exact OSEqProvable.trans hstep₁ hstep₂
  simpa using hgen [] args₁ args₂ (by simpa using h₁) (by simpa using h₂) heq

/-- Provably equal terms in a strongly sensible signature are well-sorted and lie in the same
connected component (kind). -/
public theorem OSEqProvable.wellSorted_sameKind {S : Type u} {Op : Type v} {V : Type w}
    {W : Type w'} [PartialOrder S] {T : OSTheory S Op V} (hStrong : T.sig.StronglySensible)
    {varSort : W → S} {t u : RawTerm Op W} (h : OSEqProvable T varSort t u) :
    ∃ s₁ s₂, t.HasSort T.sig varSort s₁ ∧ u.HasSort T.sig varSort s₂ ∧ SameKind s₁ s₂ := by
  induction h with
  | refl ht => exact ⟨_, _, ht, ht, sameKind_refl _⟩
  | symm _ ih =>
    obtain ⟨s₁, s₂, h₁, h₂, hk⟩ := ih
    exact ⟨s₂, s₁, h₂, h₁, sameKind_symm hk⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s₁, s₂, ht, hu₁, hk₁⟩ := ih₁
    obtain ⟨s₂', s₃, hu₂, hv, hk₂⟩ := ih₂
    exact ⟨s₁, s₃, ht, hv, sameKind_trans hk₁ (sameKind_trans (hu₁.sameKind hStrong hu₂) hk₂)⟩
  | cong hd h₁ h₂ _ =>
    exact ⟨_, _, .app hd h₁ (le_refl _), .app hd h₂ (le_refl _), sameKind_refl _⟩
  | @instEq eq _ θ hθ =>
    exact ⟨eq.lhsSort, eq.rhsSort, eq.lhs_hasSort.subst hθ, eq.rhs_hasSort.subst hθ, eq.sameKind⟩
  | @assoc d hd s hdom hcod _ _ _ _ h₁ h₂ h₃ =>
    have h12 : (RawTerm.app d.name [_, _]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h₂ .nil)) (le_of_eq hcod)
    have h23 : (RawTerm.app d.name [_, _]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₂ (.cons h₃ .nil)) (le_of_eq hcod)
    refine ⟨s, s, .app hd.mem (hdom ▸ List.Forall₂.cons h12 (.cons h₃ .nil)) (le_of_eq hcod),
      .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h23 .nil)) (le_of_eq hcod), sameKind_refl _⟩
  | @comm d hd s hdom hcod _ _ _ h₁ h₂ =>
    exact ⟨s, s, .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h₂ .nil)) (le_of_eq hcod),
      .app hd.mem (hdom ▸ List.Forall₂.cons h₂ (.cons h₁ .nil)) (le_of_eq hcod), sameKind_refl _⟩
  | @idLeft d hd s hdom hcod _ he _ _ ht =>
    exact ⟨s, s,
      .app hd.mem (hdom ▸ List.Forall₂.cons he.liftGround (.cons ht .nil)) (le_of_eq hcod),
      ht, sameKind_refl _⟩
  | @idRight d hd s hdom hcod _ he _ _ ht =>
    exact ⟨s, s,
      .app hd.mem (hdom ▸ List.Forall₂.cons ht (.cons he.liftGround .nil)) (le_of_eq hcod),
      ht, sameKind_refl _⟩

/-! ### Structural equivalence `=_A` and oriented rewriting modulo `A` -/

/-- Structural equivalence `t =_A u` generated by the structural attributes `T.attrs` while
staying below a sort bound `sBound`. -/
public inductive AEquiv {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (varSort : W → S) :
    S → RawTerm Op W → RawTerm Op W → Prop where
  | refl {s : S} {t : RawTerm Op W} (ht : t.HasSort T.sig varSort s) :
      AEquiv T varSort s t t
  | symm {s : S} {t u : RawTerm Op W} (h : AEquiv T varSort s t u) :
      AEquiv T varSort s u t
  | trans {s : S} {t u v : RawTerm Op W}
      (h₁ : AEquiv T varSort s t u) (h₂ : AEquiv T varSort s u v) :
      AEquiv T varSort s t v
  | mono {s s' : S} {t u : RawTerm Op W} (hle : s ≤ s') (h : AEquiv T varSort s t u) :
      AEquiv T varSort s' t u
  | cong {d : OpDecl S Op} (hd : d ∈ T.sig.ops) {s si : S} (hcod : d.cod ≤ s)
      {pre post : List (RawTerm Op W)} {a a' : RawTerm Op W}
      {dsPre dsPost : List S} (hdom : d.dom = dsPre ++ si :: dsPost)
      (hpre : List.Forall₂ (RawTerm.HasSort T.sig varSort) pre dsPre)
      (hpost : List.Forall₂ (RawTerm.HasSort T.sig varSort) post dsPost)
      (heq : AEquiv T varSort si a a') :
      AEquiv T varSort s (.app d.name (pre ++ a :: post)) (.app d.name (pre ++ a' :: post))
  | assoc {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      (ha : StructAttr.assoc d hd s hdom hcod ∈ T.attrs)
      {t₁ t₂ t₃ : RawTerm Op W}
      (h₁ : t₁.HasSort T.sig varSort s) (h₂ : t₂.HasSort T.sig varSort s)
      (h₃ : t₃.HasSort T.sig varSort s) :
      AEquiv T varSort s
        (.app d.name [.app d.name [t₁, t₂], t₃])
        (.app d.name [t₁, .app d.name [t₂, t₃]])
  | comm {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      (ha : StructAttr.comm d hd s hdom hcod ∈ T.attrs)
      {t₁ t₂ : RawTerm Op W}
      (h₁ : t₁.HasSort T.sig varSort s) (h₂ : t₂.HasSort T.sig varSort s) :
      AEquiv T varSort s (.app d.name [t₁, t₂]) (.app d.name [t₂, t₁])
  | idLeft {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      {e : RawTerm Op Empty} {he : e.HasSort T.sig Empty.elim s}
      (ha : StructAttr.id d hd s hdom hcod e he ∈ T.attrs)
      {t : RawTerm Op W} (ht : t.HasSort T.sig varSort s) :
      AEquiv T varSort s (.app d.name [e.liftGround, t]) t
  | idRight {d : OpDecl S Op} {hd : T.sig.IsMaxRep d} {s : S}
      {hdom : d.dom = [s, s]} {hcod : d.cod = s}
      {e : RawTerm Op Empty} {he : e.HasSort T.sig Empty.elim s}
      (ha : StructAttr.id d hd s hdom hcod e he ∈ T.attrs)
      {t : RawTerm Op W} (ht : t.HasSort T.sig varSort s) :
      AEquiv T varSort s (.app d.name [t, e.liftGround]) t

/-- Both sides of an `AEquiv s` derivation have sort `s`. -/
public theorem AEquiv.hasSort {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {varSort : W → S} {s : S}
    {t u : RawTerm Op W} (h : AEquiv T varSort s t u) :
    t.HasSort T.sig varSort s ∧ u.HasSort T.sig varSort s := by
  induction h with
  | refl ht => exact ⟨ht, ht⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | mono hle _ ih => exact ⟨ih.1.mono hle, ih.2.mono hle⟩
  | cong hd hcod hdom hpre hpost _ ih =>
    have h₁ : List.Forall₂ (RawTerm.HasSort T.sig varSort) (_ ++ _ :: _) _ :=
      hdom.symm ▸ forall₂_append_of hpre (.cons ih.1 hpost)
    have h₂ : List.Forall₂ (RawTerm.HasSort T.sig varSort) (_ ++ _ :: _) _ :=
      hdom.symm ▸ forall₂_append_of hpre (.cons ih.2 hpost)
    exact ⟨.app hd h₁ hcod, .app hd h₂ hcod⟩
  | @assoc d hd s hdom hcod _ _ _ _ h₁ h₂ h₃ =>
    have h12 : (RawTerm.app d.name [_, _]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h₂ .nil)) (le_of_eq hcod)
    have h23 : (RawTerm.app d.name [_, _]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₂ (.cons h₃ .nil)) (le_of_eq hcod)
    exact ⟨.app hd.mem (hdom ▸ List.Forall₂.cons h12 (.cons h₃ .nil)) (le_of_eq hcod),
      .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h23 .nil)) (le_of_eq hcod)⟩
  | @comm d hd s hdom hcod _ _ _ h₁ h₂ =>
    exact ⟨.app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h₂ .nil)) (le_of_eq hcod),
      .app hd.mem (hdom ▸ List.Forall₂.cons h₂ (.cons h₁ .nil)) (le_of_eq hcod)⟩
  | @idLeft d hd s hdom hcod _ he _ _ ht =>
    exact ⟨.app hd.mem (hdom ▸ List.Forall₂.cons he.liftGround (.cons ht .nil)) (le_of_eq hcod), ht⟩
  | @idRight d hd s hdom hcod _ he _ _ ht =>
    exact ⟨.app hd.mem (hdom ▸ List.Forall₂.cons ht (.cons he.liftGround .nil)) (le_of_eq hcod), ht⟩

/-- One oriented equational rewrite step `t →_E u` applying an equation in `T.eqs` left-to-right
at root or inside a well-sorted argument position. -/
public inductive RewriteStepE {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (varSort : W → S) :
    RawTerm Op W → RawTerm Op W → Prop where
  | root {eq : OSEquation S Op V T.sig} (heq : eq ∈ T.eqs)
      (θ : V → RawTerm Op W)
      (hθ : ∀ x, (θ x).HasSort T.sig varSort (eq.varSort x)) :
      RewriteStepE T varSort (eq.lhs.subst θ) (eq.rhs.subst θ)
  | cong {d : OpDecl S Op} (hd : d ∈ T.sig.ops)
      {pre post : List (RawTerm Op W)} {a a' : RawTerm Op W}
      (hargs : List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ a :: post) d.dom)
      (hargs' : List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ a' :: post) d.dom)
      (hstep : RewriteStepE T varSort a a') :
      RewriteStepE T varSort (.app d.name (pre ++ a :: post)) (.app d.name (pre ++ a' :: post))

/-- One oriented rewrite step modulo structural axioms `A` at sort bound `k`:
`t =_A t₁ →_E t₂ =_A u`. -/
@[expose]
public def RewriteStepModA {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (varSort : W → S) (k : S)
    (t u : RawTerm Op W) : Prop :=
  ∃ t₁ t₂, AEquiv T varSort k t t₁ ∧ RewriteStepE T varSort t₁ t₂ ∧ AEquiv T varSort k t₂ u

/-- Multi-step rewriting modulo `A` at sort bound `k`. -/
public abbrev RewriteModAStar {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (varSort : W → S) (k : S) :
    RawTerm Op W → RawTerm Op W → Prop :=
  Relation.ReflTransGen (RewriteStepModA T varSort k)

/-! ### Maude functional-module properties -/

/-- Every equation `l = r` in `T.eqs` is sort-decreasing: every sort valid for `l` is also valid
for `r` (and under strong sensibility with non-variable `l`, this implies sort-decreasingness
for all substitutions). -/
@[expose]
public def OSTheory.IsSortDecreasing {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) : Prop :=
  ∀ eq ∈ T.eqs, ∀ s, eq.lhs.HasSort T.sig eq.varSort s → eq.rhs.HasSort T.sig eq.varSort s

/-- Operational termination of oriented rewriting `→_E` (well-foundedness of the reverse step
relation on open terms). -/
@[expose]
public def OSTheory.IsOperationallyTerminating {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] (T : OSTheory S Op V) : Prop :=
  ∀ varSort : V → S, WellFounded (fun u t ↦ RewriteStepE T varSort t u)

/-- Every equation in `T.eqs` has a non-variable left-hand side. -/
@[expose]
public def OSTheory.HasNonVarLHS {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) : Prop :=
  ∀ eq ∈ T.eqs, ∃ op args, eq.lhs = .app op args

/-- Operational termination and sort-decreasingness imply that no equation has a bare variable as
its left-hand side (since `x → r` with `r : sort(x)` generates an infinite rewrite chain). -/
public theorem OSTheory.hasNonVarLHS_of_terminating {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {T : OSTheory S Op V}
    (hSD : T.IsSortDecreasing) (hTerm : T.IsOperationallyTerminating) :
    T.HasNonVarLHS := by
  classical
  intro eq heq
  cases h : eq.lhs with
  | app op args => exact ⟨op, args, rfl⟩
  | var x =>
    have hlhs : eq.lhs.HasSort T.sig eq.varSort (eq.varSort x) := h ▸ .var (le_refl _)
    have hrhs : eq.rhs.HasSort T.sig eq.varSort (eq.varSort x) := hSD eq heq (eq.varSort x) hlhs
    let seq : ℕ → RawTerm Op V :=
      Nat.rec (.var x) (fun _ cur ↦ eq.rhs.subst (fun y ↦ if y = x then cur else .var y))
    have hsort : ∀ n, (seq n).HasSort T.sig eq.varSort (eq.varSort x) := by
      intro n
      induction n with
      | zero => exact .var (le_refl _)
      | succ n ih =>
        refine hrhs.subst fun y ↦ ?_
        by_cases hy : y = x
        · subst hy; simpa using ih
        · simp only [hy, ↓reduceIte]; exact .var (le_refl _)
    have hstep : ∀ n, RewriteStepE T eq.varSort (seq n) (seq (n + 1)) := by
      intro n
      let θ : V → RawTerm Op V := fun y ↦ if y = x then seq n else .var y
      have hθ : ∀ y, (θ y).HasSort T.sig eq.varSort (eq.varSort y) := by
        intro y
        by_cases hy : y = x
        · subst hy; simpa [θ] using hsort n
        · simp only [θ, hy, ↓reduceIte]; exact .var (le_refl _)
      have hroot := RewriteStepE.root (T := T) (varSort := eq.varSort) heq θ hθ
      have hseq0 : eq.lhs.subst θ = seq n := by simp [h, θ]
      rw [hseq0] at hroot
      exact hroot
    have hno : ∀ t, Acc (fun u t ↦ RewriteStepE T eq.varSort t u) t →
        ∀ n, seq n = t → False := by
      intro t hacc
      induction hacc with
      | intro t _ ih =>
        intro n hn
        exact ih (seq (n + 1)) (hn ▸ hstep n) (n + 1) rfl
    exact False.elim (hno (seq 0) ((hTerm eq.varSort).apply (seq 0)) 0 rfl)

/-- Open-term Church–Rosser / confluence modulo `A` in variable context `varSort`: provably equal
terms of kind `k` reduce via `→*_{E/A}` to `A`-equivalent terms. -/
@[expose]
public def OSTheory.IsConfluentModA {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hTop : HasKindTop S) (W : Type w') (varSort : W → S) : Prop :=
  ∀ {t u : RawTerm Op W} {s₁ s₂ : S},
    t.HasSort T.sig varSort s₁ → u.HasSort T.sig varSort s₂ →
    OSEqProvable T varSort t u →
    ∃ w₁ w₂,
      RewriteModAStar T varSort (kindTop hTop s₁) t w₁ ∧
      RewriteModAStar T varSort (kindTop hTop s₁) u w₂ ∧
      AEquiv T varSort (kindTop hTop s₁) w₁ w₂

/-- Ground confluence modulo `A` (Church–Rosser on ground terms `W = Empty`,
`main.tex`, Section 2.1). -/
public abbrev OSTheory.IsGroundConfluentModA {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] (T : OSTheory S Op V) (hTop : HasKindTop S) : Prop :=
  T.IsConfluentModA hTop Empty Empty.elim

/-- Sufficient completeness with respect to the constructor subsignature `Ω ⊆ Σ`: every ground
term `t ∈ T_{Σ, s}` is provably equal in `ℰ` to some ground constructor term `u ∈ T_{Ω, s}`
(`main.tex`, Section 2.1). -/
@[expose]
public def OSTheory.IsSufficientlyComplete {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] (T : OSTheory S Op V) : Prop :=
  ∀ (s : S) (t : RawTerm Op Empty),
    t.HasSort T.sig Empty.elim s →
    ∃ u : RawTerm Op Empty, u.HasSort T.ctors Empty.elim s ∧ OSEqProvable T Empty.elim t u

end

end Papers.arxiv_2604_19475
