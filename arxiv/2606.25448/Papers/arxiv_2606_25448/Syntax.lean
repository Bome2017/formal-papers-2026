module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Niederhauser, Aart Middeldorp,
   "Towards an HRS Category in TermCOMP", arXiv:2606.25448, https://arxiv.org/abs/2606.25448.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.MultiApp

/-! # Simple Types, Signatures, and Church-Style Locally Nameless λ-Terms

This module formalizes the syntax of simple types, higher-order signatures, and Church-style
locally nameless simply-typed $\lambda$-terms from Section 2 (`sec:preliminaries`) of
Niederhauser and Middeldorp, *Towards an HRS Category in TermCOMP* (`arXiv:2606.25448`).

Simple types reuse `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty`, and `TTerm.erase` maps
Church-style locally nameless terms into `Cslib`'s untyped locally nameless `Term (F ⊕ V)`.

## Main definitions

* `IsSort`, `arrowList`, `argTypes`, `returnSort`, `typeArity`: simple-type spine helpers.
* `Signature`: sorts `S`, typed function symbols `F`, and typed variables `V` with infinitely
  many variables of every simple type.
* `TTerm`: Church-style locally nameless simply-typed $\lambda$-terms over `F ⊕ V`, with
  `erase`, `multiApp`, `spineHead`, `spineArgs`, `absList`, `openRec`, `closeRec`, `LcAt`, `LC`,
  `shift`, `psubst`, `substVar`, `fv`, and `fvVars`.

## Main results

* `arrowList_argTypes_returnSort`: canonical decomposition
  $\sigma_1 \to \cdots \to \sigma_n \to \iota$ of every simple type.
* `TTerm.multiApp_spineHead_spineArgs`, `TTerm.multiApp_eq_iff_of_isHeadTerm`: Wadsworth
  spine decomposition uniqueness.
* Standard locally nameless commutation laws for opening, closing, shifting, and simultaneous
  substitution on `TTerm`.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.LambdaCalculus.LocallyNameless.Stlc

universe u v w

/-! ### Simple Types -/

section Types

variable {S : Type u}

/-- A simple type is a sort (base type). -/
@[expose] def IsSort : Ty S → Prop
  | .base _ => True
  | .arrow _ _ => False

instance instDecidablePredIsSort : DecidablePred (IsSort (S := S))
  | .base _ => isTrue trivial
  | .arrow _ _ => isFalse id

/-- Right-associated arrow type $\sigma_1 \to \cdots \to \sigma_n \to \tau$. -/
@[expose] def arrowList : List (Ty S) → Ty S → Ty S
  | [], τ => τ
  | σ :: σs, τ => .arrow σ (arrowList σs τ)

/-- The list of argument types $\sigma_1, \dots, \sigma_n$ of
$\sigma_1 \to \cdots \to \sigma_n \to \iota$. -/
@[expose] def argTypes : Ty S → List (Ty S)
  | .base _ => []
  | .arrow σ τ => σ :: argTypes τ

/-- The target sort $\iota$ of $\sigma_1 \to \cdots \to \sigma_n \to \iota$. -/
@[expose] def returnSort : Ty S → S
  | .base ι => ι
  | .arrow _ τ => returnSort τ

/-- The number of leading arrow arguments of a simple type. -/
@[expose] def typeArity (τ : Ty S) : ℕ := (argTypes τ).length

@[simp] theorem arrowList_nil (τ : Ty S) : arrowList [] τ = τ := rfl

@[simp] theorem arrowList_cons (σ : Ty S) (σs : List (Ty S)) (τ : Ty S) :
    arrowList (σ :: σs) τ = .arrow σ (arrowList σs τ) := rfl

@[simp] theorem argTypes_base (ι : S) : argTypes (.base ι) = [] := rfl

@[simp] theorem argTypes_arrow (σ τ : Ty S) : argTypes (.arrow σ τ) = σ :: argTypes τ := rfl

@[simp] theorem returnSort_base (ι : S) : returnSort (.base ι) = ι := rfl

@[simp] theorem returnSort_arrow (σ τ : Ty S) : returnSort (.arrow σ τ) = returnSort τ := rfl

@[simp] theorem typeArity_base (ι : S) : typeArity (.base ι) = 0 := rfl

@[simp] theorem typeArity_arrow (σ τ : Ty S) :
    typeArity (.arrow σ τ) = typeArity τ + 1 := rfl

theorem typeArity_eq_length (τ : Ty S) : typeArity τ = (argTypes τ).length := rfl

/-- Every simple type decomposes uniquely as $\sigma_1 \to \cdots \to \sigma_n \to \iota$. -/
theorem arrowList_argTypes_returnSort (τ : Ty S) :
    arrowList (argTypes τ) (.base (returnSort τ)) = τ := by
  induction τ with
  | base _ => rfl
  | arrow _ _ _ ih => simp [ih]

/-- Append law for right-associated arrow lists. -/
theorem arrowList_append (σs₁ σs₂ : List (Ty S)) (τ : Ty S) :
    arrowList (σs₁ ++ σs₂) τ = arrowList σs₁ (arrowList σs₂ τ) := by
  induction σs₁ with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `argTypes` of an `arrowList`. -/
theorem argTypes_arrowList (σs : List (Ty S)) (τ : Ty S) :
    argTypes (arrowList σs τ) = σs ++ argTypes τ := by
  induction σs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `returnSort` of an `arrowList`. -/
theorem returnSort_arrowList (σs : List (Ty S)) (τ : Ty S) :
    returnSort (arrowList σs τ) = returnSort τ := by
  induction σs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Injectivity of `arrowList` when the argument type lists have equal length. -/
theorem arrowList_eq_iff_of_length_eq {σs₁ σs₂ : List (Ty S)} {τ₁ τ₂ : Ty S}
    (hlen : σs₁.length = σs₂.length) :
    arrowList σs₁ τ₁ = arrowList σs₂ τ₂ ↔ σs₁ = σs₂ ∧ τ₁ = τ₂ := by
  induction σs₁ generalizing σs₂ with
  | nil =>
    cases σs₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons σ₁ σs₁ ih =>
    cases σs₂ with
    | nil => simp at hlen
    | cons σ₂ σs₂ =>
      simp only [arrowList_cons, Ty.arrow.injEq, List.cons.injEq]
      have hlen' : σs₁.length = σs₂.length := by simpa using hlen
      rw [ih hlen']
      tauto

/-- If `arrowList σs τ = .base ι`, then `σs = []` and `τ = .base ι`. -/
theorem arrowList_eq_base_iff {σs : List (Ty S)} {τ : Ty S} {ι : S} :
    arrowList σs τ = .base ι ↔ σs = [] ∧ τ = .base ι := by
  cases σs with
  | nil => simp
  | cons _ _ => simp

end Types

/-! ### Signatures -/

/-- A higher-order signature over sorts `S`, function symbols `F`, and variables `V`,
assuming infinitely many variables of every simple type (Section 2). -/
@[ext]
structure Signature (S : Type u) (F : Type v) (V : Type w) where
  /-- Typing assignment for function symbols $\mathcal{F}$. -/
  tyF : F → Ty S
  /-- Typing assignment for variables $\mathcal{V}$. -/
  tyV : V → Ty S
  /-- Infinitely many variables of every simple type $\sigma \in \mathcal{T}$. -/
  inf_vars : ∀ τ : Ty S, Infinite { x : V // tyV x = τ }
  /-- The variable type $\mathcal{V}$ is infinite. -/
  infinite_var : Infinite V

namespace Signature

variable {S : Type u} {F : Type v} {V : Type w}

/-- Typing assignment on heads $h \in \mathcal{F} \cup \mathcal{V}$. -/
@[expose] def tyHead (sig : Signature S F V) : F ⊕ V → Ty S :=
  Sum.elim sig.tyF sig.tyV

@[simp] theorem tyHead_inl (sig : Signature S F V) (f : F) :
    sig.tyHead (.inl f) = sig.tyF f := rfl

@[simp] theorem tyHead_inr (sig : Signature S F V) (x : V) :
    sig.tyHead (.inr x) = sig.tyV x := rfl

/-- The sum of function symbols and variables is infinite. -/
theorem infinite_head (sig : Signature S F V) : Infinite (F ⊕ V) := by
  have : Infinite V := sig.infinite_var
  exact Infinite.of_injective Sum.inr Sum.inr_injective

/-- For any simple type `τ` and finite set of avoided variables `L`, there exists a fresh
variable of type `τ`. -/
theorem exists_fresh_var (sig : Signature S F V) (τ : Ty S) (L : Finset V) :
    ∃ x : V, sig.tyV x = τ ∧ x ∉ L := by
  classical
  have : Infinite { x : V // sig.tyV x = τ } := sig.inf_vars τ
  let L' : Finset { x : V // sig.tyV x = τ } := L.subtype (fun x ↦ sig.tyV x = τ)
  obtain ⟨⟨x, hx⟩, hnot⟩ := Infinite.exists_notMem_finset L'
  exact ⟨x, hx, fun hmem ↦ hnot (Finset.mem_subtype.mpr hmem)⟩

/-- For any list of types `σs` and finite set `L`, there exists a list of pairwise distinct fresh
variables with those types. -/
theorem exists_fresh_vars (sig : Signature S F V) (σs : List (Ty S)) (L : Finset V) :
    ∃ xs : List V, xs.length = σs.length ∧ xs.Nodup ∧
      List.Forall₂ (fun x σ ↦ sig.tyV x = σ) xs σs ∧ ∀ x ∈ xs, x ∉ L := by
  classical
  induction σs generalizing L with
  | nil => exact ⟨[], rfl, List.nodup_nil, .nil, by simp⟩
  | cons σ σs ih =>
    obtain ⟨x, hx, hxL⟩ := sig.exists_fresh_var σ L
    obtain ⟨xs, hlen, hnd, hty, hnot⟩ := ih (insert x L)
    refine ⟨x :: xs, by simp [hlen], List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd⟩,
      .cons hx hty, fun y hy ↦ ?_⟩
    · exact hnot x hmem (Finset.mem_insert_self x L)
    · rcases List.mem_cons.mp hy with rfl | hmem
      · exact hxL
      · exact fun hyL ↦ hnot y hmem (Finset.mem_insert_of_mem hyL)

end Signature

/-! ### Church-Style Locally Nameless Simply-Typed λ-Terms -/

/-- Church-style locally nameless $\lambda$-terms with heads in `F ⊕ V` and domain type
annotations on abstractions. -/
inductive TTerm (S : Type u) (F : Type v) (V : Type w)
  /-- Bound variable with de Bruijn index. -/
  | bvar : ℕ → TTerm S F V
  /-- Free head: `Sum.inl f` for $f \in \mathcal{F}$, `Sum.inr x` for $x \in \mathcal{V}$. -/
  | fvar : F ⊕ V → TTerm S F V
  /-- Typed lambda abstraction $\lambda (x : \sigma). M$. -/
  | abs : Ty S → TTerm S F V → TTerm S F V
  /-- Function application $M\,N$. -/
  | app : TTerm S F V → TTerm S F V → TTerm S F V

namespace TTerm

variable {S : Type u} {F : Type v} {V : Type w}

/-- Type erasure into `Cslib`'s untyped locally nameless `Term (F ⊕ V)`. -/
@[expose] def erase : TTerm S F V → Term (F ⊕ V)
  | .bvar i => .bvar i
  | .fvar h => .fvar h
  | .abs _ M => .abs M.erase
  | .app M N => .app M.erase N.erase

@[simp] theorem erase_bvar (i : ℕ) : (bvar i : TTerm S F V).erase = .bvar i := rfl
@[simp] theorem erase_fvar (h : F ⊕ V) : (fvar h : TTerm S F V).erase = .fvar h := rfl
@[simp] theorem erase_abs (σ : Ty S) (M : TTerm S F V) : (abs σ M).erase = .abs M.erase := rfl
@[simp] theorem erase_app (M N : TTerm S F V) :
    (app M N).erase = .app M.erase N.erase := rfl

/-- Whether a term is a lambda abstraction. -/
@[expose] def IsAbs : TTerm S F V → Prop
  | .abs _ _ => True
  | _ => False

instance instDecidablePredIsAbs : DecidablePred (IsAbs (S := S) (F := F) (V := V))
  | .abs _ _ => isTrue trivial
  | .bvar _ => isFalse id
  | .fvar _ => isFalse id
  | .app _ _ => isFalse id

/-- Whether a term is a head-term $H_\sigma$ (not an application). -/
@[expose] def IsHeadTerm : TTerm S F V → Prop
  | .app _ _ => False
  | _ => True

instance instDecidablePredIsHeadTerm : DecidablePred (IsHeadTerm (S := S) (F := F) (V := V))
  | .app _ _ => isFalse id
  | .bvar _ => isTrue trivial
  | .fvar _ => isTrue trivial
  | .abs _ _ => isTrue trivial

/-- Structural size of a term, invariant under opening and closing with variables. -/
@[expose] def size : TTerm S F V → ℕ
  | .bvar _ => 1
  | .fvar _ => 1
  | .abs _ M => M.size + 1
  | .app M N => M.size + N.size + 1

/-- Left-associative spine application $M\,t_1 \cdots t_n$. -/
@[expose] def multiApp (M : TTerm S F V) : List (TTerm S F V) → TTerm S F V
  | [] => M
  | a :: as => (M.app a).multiApp as

/-- The head-term $s \in H$ of a spine $s\,t_1 \cdots t_n$. -/
@[expose] def spineHead : TTerm S F V → TTerm S F V
  | .app M _ => M.spineHead
  | t => t

/-- The argument list $[t_1, \dots, t_n]$ of a spine $s\,t_1 \cdots t_n$. -/
@[expose] def spineArgs : TTerm S F V → List (TTerm S F V)
  | .app M N => M.spineArgs ++ [N]
  | _ => []

/-- Iterated typed lambda abstraction $\lambda (x_1 : \sigma_1), \dots, (x_n : \sigma_n). M$. -/
@[expose] def absList : List (Ty S) → TTerm S F V → TTerm S F V
  | [], M => M
  | σ :: σs, M => .abs σ (absList σs M)

/-- Variable opening at bound index `i`: replaces `bvar i` by `u` in `t`. -/
@[expose] def openRec : TTerm S F V → ℕ → TTerm S F V → TTerm S F V
  | .bvar j, i, u => if i = j then u else .bvar j
  | .fvar h, _, _ => .fvar h
  | .abs σ M, i, u => .abs σ (M.openRec (i + 1) u)
  | .app M N, i, u => .app (M.openRec i u) (N.openRec i u)

/-- Variable opening at the outermost binder (`i = 0`). -/
@[expose] def open' (M u : TTerm S F V) : TTerm S F V := M.openRec 0 u

/-- Variable closing of head `h` into bound index `k`. -/
@[expose] def closeRec [DecidableEq F] [DecidableEq V] :
    TTerm S F V → ℕ → F ⊕ V → TTerm S F V
  | .bvar i, _, _ => .bvar i
  | .fvar h', k, h => if h = h' then .bvar k else .fvar h'
  | .abs σ M, k, h => .abs σ (M.closeRec (k + 1) h)
  | .app M N, k, h => .app (M.closeRec k h) (N.closeRec k h)

/-- Variable closing at the outermost binder (`k = 0`). -/
@[expose] def close [DecidableEq F] [DecidableEq V] (M : TTerm S F V) (h : F ⊕ V) : TTerm S F V :=
  M.closeRec 0 h

/-- Bound-index level check: all bound indices in `t` are strictly below `k`. -/
@[expose] def LcAt : TTerm S F V → ℕ → Bool
  | .bvar i, k => i < k
  | .fvar _, _ => true
  | .abs _ M, k => M.LcAt (k + 1)
  | .app M N, k => M.LcAt k && N.LcAt k

/-- Local closure: no dangling bound variables (`t.LcAt 0 = true`). -/
@[expose] def LC (t : TTerm S F V) : Prop := t.LcAt 0 = true

/-- De Bruijn index shifting above cutoff `c` by `d`. -/
@[expose] def shift : TTerm S F V → ℕ → ℕ → TTerm S F V
  | .bvar i, c, d => if i < c then .bvar i else .bvar (i + d)
  | .fvar h, _, _ => .fvar h
  | .abs σ M, c, d => .abs σ (M.shift (c + 1) d)
  | .app M N, c, d => .app (M.shift c d) (N.shift c d)

/-- Simultaneous capture-avoiding substitution of all free variables $x \in \mathcal{V}$ by `σ x`,
leaving function symbols $f \in \mathcal{F}$ fixed. -/
@[expose] def psubst : TTerm S F V → (V → TTerm S F V) → TTerm S F V
  | .bvar i, _ => .bvar i
  | .fvar (.inl f), _ => .fvar (.inl f)
  | .fvar (.inr x), σ => σ x
  | .abs τ M, σ => .abs τ (M.psubst σ)
  | .app M N, σ => .app (M.psubst σ) (N.psubst σ)

/-- Single-variable substitution $M\{x \mapsto u\}$. -/
@[expose] def substVar [DecidableEq V] (M : TTerm S F V) (x : V) (u : TTerm S F V) :
    TTerm S F V :=
  M.psubst (fun y ↦ if y = x then u else .fvar (.inr y))

/-- Free heads $h \in \mathcal{F} \cup \mathcal{V}$ of a term. -/
@[expose] def fv [DecidableEq F] [DecidableEq V] : TTerm S F V → Finset (F ⊕ V)
  | .bvar _ => ∅
  | .fvar h => {h}
  | .abs _ M => M.fv
  | .app M N => M.fv ∪ N.fv

/-- Free variables $x \in \mathcal{V}$ of a term (excluding function symbols). -/
@[expose] def fvVars [DecidableEq V] : TTerm S F V → Finset V
  | .bvar _ => ∅
  | .fvar (.inl _) => ∅
  | .fvar (.inr x) => {x}
  | .abs _ M => M.fvVars
  | .app M N => M.fvVars ∪ N.fvVars

@[simp] theorem multiApp_nil (M : TTerm S F V) : M.multiApp [] = M := rfl
@[simp] theorem multiApp_cons (M a : TTerm S F V) (as : List (TTerm S F V)) :
    M.multiApp (a :: as) = (M.app a).multiApp as := rfl

@[simp] theorem spineHead_bvar (i : ℕ) : (bvar i : TTerm S F V).spineHead = .bvar i := rfl
@[simp] theorem spineHead_fvar (h : F ⊕ V) : (fvar h : TTerm S F V).spineHead = .fvar h := rfl
@[simp] theorem spineHead_abs (σ : Ty S) (M : TTerm S F V) :
    (abs σ M).spineHead = .abs σ M := rfl
@[simp] theorem spineHead_app (M N : TTerm S F V) : (app M N).spineHead = M.spineHead := rfl

@[simp] theorem spineArgs_bvar (i : ℕ) : (bvar i : TTerm S F V).spineArgs = [] := rfl
@[simp] theorem spineArgs_fvar (h : F ⊕ V) : (fvar h : TTerm S F V).spineArgs = [] := rfl
@[simp] theorem spineArgs_abs (σ : Ty S) (M : TTerm S F V) : (abs σ M).spineArgs = [] := rfl
@[simp] theorem spineArgs_app (M N : TTerm S F V) :
    (app M N).spineArgs = M.spineArgs ++ [N] := rfl

@[simp] theorem absList_nil (M : TTerm S F V) : absList [] M = M := rfl
@[simp] theorem absList_cons (σ : Ty S) (σs : List (Ty S)) (M : TTerm S F V) :
    absList (σ :: σs) M = .abs σ (absList σs M) := rfl

@[simp] theorem size_bvar (i : ℕ) : (bvar i : TTerm S F V).size = 1 := rfl
@[simp] theorem size_fvar (h : F ⊕ V) : (fvar h : TTerm S F V).size = 1 := rfl
@[simp] theorem size_abs (σ : Ty S) (M : TTerm S F V) : (abs σ M).size = M.size + 1 := rfl
@[simp] theorem size_app (M N : TTerm S F V) : (app M N).size = M.size + N.size + 1 := rfl

@[simp] theorem not_isAbs_bvar (i : ℕ) : ¬ (bvar i : TTerm S F V).IsAbs := id
@[simp] theorem not_isAbs_fvar (h : F ⊕ V) : ¬ (fvar h : TTerm S F V).IsAbs := id
@[simp] theorem isAbs_abs (σ : Ty S) (M : TTerm S F V) : (abs σ M).IsAbs := trivial
@[simp] theorem not_isAbs_app (M N : TTerm S F V) : ¬ (app M N).IsAbs := id

@[simp] theorem openRec_bvar (j i : ℕ) (u : TTerm S F V) :
    (bvar j).openRec i u = if i = j then u else .bvar j := rfl
@[simp] theorem openRec_fvar (h : F ⊕ V) (i : ℕ) (u : TTerm S F V) :
    (fvar h).openRec i u = .fvar h := rfl
@[simp] theorem openRec_abs (σ : Ty S) (M : TTerm S F V) (i : ℕ) (u : TTerm S F V) :
    (abs σ M).openRec i u = .abs σ (M.openRec (i + 1) u) := rfl
@[simp] theorem openRec_app (M N : TTerm S F V) (i : ℕ) (u : TTerm S F V) :
    (app M N).openRec i u = .app (M.openRec i u) (N.openRec i u) := rfl

theorem open'_eq_openRec (M u : TTerm S F V) : M.open' u = M.openRec 0 u := rfl
@[simp] theorem open'_bvar_zero (u : TTerm S F V) : (bvar 0).open' u = u := rfl
@[simp] theorem open'_bvar_succ (i : ℕ) (u : TTerm S F V) :
    (bvar (i + 1)).open' u = .bvar (i + 1) := rfl
@[simp] theorem open'_fvar (h : F ⊕ V) (u : TTerm S F V) : (fvar h).open' u = .fvar h := rfl
@[simp] theorem open'_abs (σ : Ty S) (M u : TTerm S F V) :
    (abs σ M).open' u = .abs σ (M.openRec 1 u) := rfl
@[simp] theorem open'_app (M N u : TTerm S F V) :
    (app M N).open' u = .app (M.open' u) (N.open' u) := rfl

@[simp] theorem closeRec_bvar [DecidableEq F] [DecidableEq V] (i k : ℕ) (h : F ⊕ V) :
    (bvar i : TTerm S F V).closeRec k h = .bvar i := rfl
@[simp] theorem closeRec_fvar [DecidableEq F] [DecidableEq V] (h' : F ⊕ V) (k : ℕ) (h : F ⊕ V) :
    (fvar h' : TTerm S F V).closeRec k h = if h = h' then .bvar k else .fvar h' := rfl
@[simp] theorem closeRec_abs [DecidableEq F] [DecidableEq V] (σ : Ty S) (M : TTerm S F V)
    (k : ℕ) (h : F ⊕ V) :
    (abs σ M).closeRec k h = .abs σ (M.closeRec (k + 1) h) := rfl
@[simp] theorem closeRec_app [DecidableEq F] [DecidableEq V] (M N : TTerm S F V) (k : ℕ)
    (h : F ⊕ V) :
    (app M N).closeRec k h = .app (M.closeRec k h) (N.closeRec k h) := rfl

theorem close_eq_closeRec [DecidableEq F] [DecidableEq V] (M : TTerm S F V) (h : F ⊕ V) :
    M.close h = M.closeRec 0 h := rfl

@[simp] theorem lcAt_bvar (i k : ℕ) : (bvar i : TTerm S F V).LcAt k = decide (i < k) := rfl
@[simp] theorem lcAt_fvar (h : F ⊕ V) (k : ℕ) : (fvar h : TTerm S F V).LcAt k = true := rfl
@[simp] theorem lcAt_abs (σ : Ty S) (M : TTerm S F V) (k : ℕ) :
    (abs σ M).LcAt k = M.LcAt (k + 1) := rfl
@[simp] theorem lcAt_app (M N : TTerm S F V) (k : ℕ) :
    (app M N).LcAt k = (M.LcAt k && N.LcAt k) := rfl

@[simp] theorem not_lc_bvar (i : ℕ) : ¬ (bvar i : TTerm S F V).LC := by simp [LC, LcAt]

@[simp] theorem shift_bvar (i c d : ℕ) :
    (bvar i : TTerm S F V).shift c d = if i < c then .bvar i else .bvar (i + d) := rfl
@[simp] theorem shift_fvar (h : F ⊕ V) (c d : ℕ) :
    (fvar h : TTerm S F V).shift c d = .fvar h := rfl
@[simp] theorem shift_abs (σ : Ty S) (M : TTerm S F V) (c d : ℕ) :
    (abs σ M).shift c d = .abs σ (M.shift (c + 1) d) := rfl
@[simp] theorem shift_app (M N : TTerm S F V) (c d : ℕ) :
    (app M N).shift c d = .app (M.shift c d) (N.shift c d) := rfl

@[simp] theorem psubst_bvar (i : ℕ) (σ : V → TTerm S F V) :
    (bvar i : TTerm S F V).psubst σ = .bvar i := rfl
@[simp] theorem psubst_fun (f : F) (σ : V → TTerm S F V) :
    (fvar (.inl f) : TTerm S F V).psubst σ = .fvar (.inl f) := rfl
@[simp] theorem psubst_var (x : V) (σ : V → TTerm S F V) :
    (fvar (.inr x) : TTerm S F V).psubst σ = σ x := rfl
@[simp] theorem psubst_abs (τ : Ty S) (M : TTerm S F V) (σ : V → TTerm S F V) :
    (abs τ M).psubst σ = .abs τ (M.psubst σ) := rfl
@[simp] theorem psubst_app (M N : TTerm S F V) (σ : V → TTerm S F V) :
    (app M N).psubst σ = .app (M.psubst σ) (N.psubst σ) := rfl

theorem substVar_eq_psubst [DecidableEq V] (M : TTerm S F V) (x : V) (u : TTerm S F V) :
    M.substVar x u = M.psubst (fun y ↦ if y = x then u else .fvar (.inr y)) := rfl
@[simp] theorem substVar_bvar [DecidableEq V] (i : ℕ) (x : V) (u : TTerm S F V) :
    (bvar i : TTerm S F V).substVar x u = .bvar i := rfl
@[simp] theorem substVar_fun [DecidableEq V] (f : F) (x : V) (u : TTerm S F V) :
    (fvar (.inl f) : TTerm S F V).substVar x u = .fvar (.inl f) := rfl
@[simp] theorem substVar_var [DecidableEq V] (y x : V) (u : TTerm S F V) :
    (fvar (.inr y) : TTerm S F V).substVar x u = if y = x then u else .fvar (.inr y) := rfl
@[simp] theorem substVar_abs [DecidableEq V] (τ : Ty S) (M : TTerm S F V) (x : V)
    (u : TTerm S F V) :
    (abs τ M).substVar x u = .abs τ (M.substVar x u) := rfl
@[simp] theorem substVar_app [DecidableEq V] (M N : TTerm S F V) (x : V) (u : TTerm S F V) :
    (app M N).substVar x u = .app (M.substVar x u) (N.substVar x u) := rfl

@[simp] theorem fv_bvar [DecidableEq F] [DecidableEq V] (i : ℕ) :
    (bvar i : TTerm S F V).fv = ∅ := rfl
@[simp] theorem fv_fvar [DecidableEq F] [DecidableEq V] (h : F ⊕ V) :
    (fvar h : TTerm S F V).fv = {h} := rfl
@[simp] theorem fv_abs [DecidableEq F] [DecidableEq V] (σ : Ty S) (M : TTerm S F V) :
    (abs σ M).fv = M.fv := rfl
@[simp] theorem fv_app [DecidableEq F] [DecidableEq V] (M N : TTerm S F V) :
    (app M N).fv = M.fv ∪ N.fv := rfl

theorem absList_append (σs₁ σs₂ : List (Ty S)) (M : TTerm S F V) :
    absList (σs₁ ++ σs₂) M = absList σs₁ (absList σs₂ M) := by
  induction σs₁ with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem absList_inj_right {σs : List (Ty S)} {M₁ M₂ : TTerm S F V}
    (h : absList σs M₁ = absList σs M₂) : M₁ = M₂ := by
  induction σs with
  | nil => exact h
  | cons _ _ ih => exact ih (TTerm.abs.inj h).2

theorem multiApp_tail (M N : TTerm S F V) (as : List (TTerm S F V)) :
    M.multiApp (as ++ [N]) = (M.multiApp as).app N := by
  induction as generalizing M with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem multiApp_append (M : TTerm S F V) (as bs : List (TTerm S F V)) :
    M.multiApp (as ++ bs) = (M.multiApp as).multiApp bs := by
  induction as generalizing M with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem isHeadTerm_spineHead (t : TTerm S F V) : t.spineHead.IsHeadTerm := by
  induction t with
  | app _ _ ih => exact ih
  | bvar | fvar | abs => trivial

theorem multiApp_spineHead_spineArgs (t : TTerm S F V) :
    t.spineHead.multiApp t.spineArgs = t := by
  induction t with
  | bvar | fvar | abs => rfl
  | app M N ih => simp [multiApp_tail, ih]

theorem spineHead_multiApp (M : TTerm S F V) (args : List (TTerm S F V)) :
    (M.multiApp args).spineHead = M.spineHead := by
  induction args generalizing M with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem spineArgs_multiApp (M : TTerm S F V) (args : List (TTerm S F V)) :
    (M.multiApp args).spineArgs = M.spineArgs ++ args := by
  induction args generalizing M with
  | nil => simp
  | cons a as ih =>
    simp only [multiApp_cons, ih, spineArgs_app, List.append_assoc, List.singleton_append]

/-- Spine decomposition is unique for head-terms. -/
theorem multiApp_eq_iff_of_isHeadTerm {h₁ h₂ : TTerm S F V} {as₁ as₂ : List (TTerm S F V)}
    (hh₁ : h₁.IsHeadTerm) (hh₂ : h₂.IsHeadTerm) :
    h₁.multiApp as₁ = h₂.multiApp as₂ ↔ h₁ = h₂ ∧ as₁ = as₂ := by
  constructor
  · intro heq
    have hhead := congrArg spineHead heq
    have hargs := congrArg spineArgs heq
    rw [spineHead_multiApp, spineHead_multiApp] at hhead
    rw [spineArgs_multiApp, spineArgs_multiApp] at hargs
    have hs₁ : h₁.spineHead = h₁ := by cases h₁ <;> first | rfl | exact hh₁.elim
    have hs₂ : h₂.spineHead = h₂ := by cases h₂ <;> first | rfl | exact hh₂.elim
    have ha₁ : h₁.spineArgs = [] := by cases h₁ <;> first | rfl | exact hh₁.elim
    have ha₂ : h₂.spineArgs = [] := by cases h₂ <;> first | rfl | exact hh₂.elim
    rw [hs₁, hs₂] at hhead
    rw [ha₁, ha₂, List.nil_append, List.nil_append] at hargs
    exact ⟨hhead, hargs⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem size_pos (t : TTerm S F V) : 0 < t.size := by
  cases t <;> simp [size]

theorem size_openRec_fvar (t : TTerm S F V) (i : ℕ) (h : F ⊕ V) :
    (t.openRec i (.fvar h)).size = t.size := by
  induction t generalizing i with
  | bvar j => simp only [openRec]; split <;> rfl
  | fvar _ => rfl
  | abs _ M ih => simp [openRec, size, ih]
  | app M N ihM ihN => simp [openRec, size, ihM, ihN]

theorem size_open_fvar (t : TTerm S F V) (h : F ⊕ V) :
    (t.open' (.fvar h)).size = t.size :=
  size_openRec_fvar t 0 h

theorem size_multiApp (h : TTerm S F V) (args : List (TTerm S F V)) :
    (h.multiApp args).size = h.size + (args.map size).sum + args.length := by
  induction args generalizing h with
  | nil => simp
  | cons a as ih =>
    simp only [multiApp_cons, ih, size, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem size_lt_multiApp_of_mem (h : TTerm S F V) {args : List (TTerm S F V)} {a : TTerm S F V}
    (ha : a ∈ args) : a.size < (h.multiApp args).size := by
  rw [size_multiApp]
  have hle : a.size ≤ (args.map size).sum := List.le_sum_of_mem (List.mem_map_of_mem ha)
  have hpos := h.size_pos
  omega

/-- Erasure commutes with `openRec`. -/
theorem erase_openRec (i : ℕ) (u t : TTerm S F V) :
    (t.openRec i u).erase = t.erase⟦i ↝ u.erase⟧ := by
  induction t generalizing i with
  | bvar j => simp only [openRec, erase_bvar, Term.openRec_bvar]; split <;> rfl
  | fvar _ => rfl
  | abs _ M ih => simp [openRec, Term.openRec_abs, ih]
  | app M N ihM ihN => simp [openRec, Term.openRec_app, ihM, ihN]

theorem erase_open (M u : TTerm S F V) : (M.open' u).erase = M.erase ^ u.erase :=
  erase_openRec 0 u M

/-- Erasure commutes with `closeRec`. -/
theorem erase_closeRec [DecidableEq F] [DecidableEq V] (k : ℕ) (h : F ⊕ V) (t : TTerm S F V) :
    (t.closeRec k h).erase = t.erase⟦k ↜ h⟧ := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar h' => simp only [closeRec, erase_fvar, Term.closeRec_fvar]; split <;> rfl
  | abs _ M ih => simp [closeRec, Term.closeRec_abs, ih]
  | app M N ihM ihN => simp [closeRec, Term.closeRec_app, ihM, ihN]

/-- Erasure preserves `LcAt`. -/
theorem lcAt_erase (k : ℕ) (t : TTerm S F V) : Term.LcAt k t.erase = t.LcAt k := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar _ => rfl
  | abs _ M ih => exact ih (k + 1)
  | app M N ihM ihN => simp [LcAt, ihM, ihN]

/-- Erasure preserves `fv`. -/
theorem fv_erase [DecidableEq F] [DecidableEq V] (t : TTerm S F V) : t.erase.fv = t.fv := by
  induction t with
  | bvar _ => rfl
  | fvar _ => rfl
  | abs _ M ih => exact ih
  | app M N ihM ihN => simp [fv, ihM, ihN]

/-- Erasure commutes with `multiApp`. -/
theorem erase_multiApp (M : TTerm S F V) (args : List (TTerm S F V)) :
    (M.multiApp args).erase = M.erase.multiApp (args.map erase) := by
  induction args generalizing M with
  | nil => rfl
  | cons a as ih => simp [ih]

/-! ### Locally Nameless Properties of `TTerm` -/

theorem lcAt_le {i j : ℕ} (hij : i ≤ j) {t : TTerm S F V} (ht : t.LcAt i = true) :
    t.LcAt j = true := by
  induction t generalizing i j with
  | bvar k =>
    simp only [LcAt, decide_eq_true_eq] at ht ⊢
    omega
  | fvar _ => rfl
  | abs _ M ih => exact ih (by omega) ht
  | app M N ihM ihN =>
    simp only [LcAt, Bool.and_eq_true] at ht ⊢
    exact ⟨ihM hij ht.1, ihN hij ht.2⟩

theorem lcAt_openRec_above {i j : ℕ} (hij : i ≤ j) {t : TTerm S F V} (ht : t.LcAt i = true)
    (u : TTerm S F V) : t.openRec j u = t := by
  induction t generalizing i j with
  | bvar k =>
    simp only [LcAt, decide_eq_true_eq] at ht
    have hne : j ≠ k := by omega
    simp [openRec, hne]
  | fvar _ => rfl
  | abs _ M ih => simp [openRec, ih (i := i + 1) (j := j + 1) (by omega) ht]
  | app M N ihM ihN =>
    simp only [LcAt, Bool.and_eq_true] at ht
    simp [openRec, ihM hij ht.1, ihN hij ht.2]

theorem openRec_eq_of_lc {t : TTerm S F V} (ht : t.LC) (k : ℕ) (u : TTerm S F V) :
    t.openRec k u = t :=
  lcAt_openRec_above (Nat.zero_le k) ht u

theorem lcAt_openRec_iff {i : ℕ} {t u : TTerm S F V} (hu : u.LcAt i = true) :
    (t.openRec i u).LcAt i = t.LcAt (i + 1) := by
  induction t generalizing i with
  | bvar k =>
    simp only [openRec, LcAt]
    by_cases hik : i = k
    · subst hik; simp [hu]
    · simp only [hik, ↓reduceIte, LcAt]
      by_cases hlt : k < i <;> simp [hlt, show k < i + 1 ↔ k < i by omega]
  | fvar _ => rfl
  | abs _ M ih => exact ih (lcAt_le (by omega) hu)
  | app M N ihM ihN => simp [openRec, LcAt, ihM hu, ihN hu]

theorem lcAt_open_iff {t u : TTerm S F V} (hu : u.LC) :
    (t.open' u).LC ↔ t.LcAt 1 = true := by
  simp only [LC, open', lcAt_openRec_iff hu]

theorem lc_abs_iff (σ : Ty S) (M : TTerm S F V) : (abs σ M).LC ↔ M.LcAt 1 = true := Iff.rfl

theorem lc_app_iff (M N : TTerm S F V) : (app M N).LC ↔ M.LC ∧ N.LC := by
  simp [LC, LcAt]

theorem lc_fvar (h : F ⊕ V) : (fvar h : TTerm S F V).LC := rfl

theorem lc_multiApp_iff (M : TTerm S F V) (args : List (TTerm S F V)) :
    (M.multiApp args).LC ↔ M.LC ∧ ∀ a ∈ args, a.LC := by
  induction args generalizing M with
  | nil => simp
  | cons a as ih =>
    simp only [multiApp_cons, ih, lc_app_iff, List.mem_cons, forall_eq_or_imp]
    tauto

theorem lcAt_absList (k : ℕ) (σs : List (Ty S)) (M : TTerm S F V) :
    (absList σs M).LcAt k = M.LcAt (k + σs.length) := by
  induction σs generalizing k with
  | nil => simp
  | cons _ σs ih =>
    simp only [absList_cons, LcAt, ih, List.length_cons]
    congr 1
    omega

theorem lc_erase_of_lc [Cslib.HasFresh (F ⊕ V)] {t : TTerm S F V} (ht : t.LC) : t.erase.LC := by
  rw [← Term.lcAt_iff_LC, lcAt_erase]
  exact ht

theorem shift_zero (c : ℕ) (t : TTerm S F V) : t.shift c 0 = t := by
  induction t generalizing c with
  | bvar i => simp only [shift]; split <;> simp
  | fvar _ => rfl
  | abs _ M ih => simp [shift, ih]
  | app M N ihM ihN => simp [shift, ihM, ihN]

theorem shift_eq_of_lcAt {c d : ℕ} {t : TTerm S F V} (ht : t.LcAt c = true) :
    t.shift c d = t := by
  induction t generalizing c with
  | bvar i =>
    simp only [LcAt, decide_eq_true_eq] at ht
    simp [shift, ht]
  | fvar _ => rfl
  | abs _ M ih => simp [shift, ih ht]
  | app M N ihM ihN =>
    simp only [LcAt, Bool.and_eq_true] at ht
    simp [shift, ihM ht.1, ihN ht.2]

theorem shift_eq_of_lc {t : TTerm S F V} (ht : t.LC) (d : ℕ) : t.shift 0 d = t :=
  shift_eq_of_lcAt ht

theorem lcAt_shift {k c d : ℕ} {t : TTerm S F V} (ht : t.LcAt k = true) :
    (t.shift c d).LcAt (k + d) = true := by
  induction t generalizing k c with
  | bvar i =>
    simp only [LcAt, decide_eq_true_eq] at ht
    simp only [shift]
    split <;> simp [LcAt] <;> omega
  | fvar _ => rfl
  | abs _ M ih =>
    simp only [shift, LcAt]
    have := ih (k := k + 1) (c := c + 1) ht
    rwa [show k + 1 + d = k + d + 1 by omega] at this
  | app M N ihM ihN =>
    simp only [LcAt, Bool.and_eq_true] at ht
    simp [shift, ihM ht.1, ihN ht.2]

theorem openRec_multiApp (i : ℕ) (u M : TTerm S F V) (args : List (TTerm S F V)) :
    (M.multiApp args).openRec i u = (M.openRec i u).multiApp (args.map (·.openRec i u)) := by
  induction args generalizing M with
  | nil => rfl
  | cons a as ih => simp [openRec, ih]

theorem open_multiApp (u M : TTerm S F V) (args : List (TTerm S F V)) :
    (M.multiApp args).open' u = (M.open' u).multiApp (args.map (·.open' u)) :=
  openRec_multiApp 0 u M args

theorem closeRec_multiApp [DecidableEq F] [DecidableEq V] (k : ℕ) (h : F ⊕ V) (M : TTerm S F V)
    (args : List (TTerm S F V)) :
    (M.multiApp args).closeRec k h =
      (M.closeRec k h).multiApp (args.map (·.closeRec k h)) := by
  induction args generalizing M with
  | nil => rfl
  | cons a as ih => simp [closeRec, ih]

theorem psubst_multiApp (σ : V → TTerm S F V) (M : TTerm S F V) (args : List (TTerm S F V)) :
    (M.multiApp args).psubst σ = (M.psubst σ).multiApp (args.map (·.psubst σ)) := by
  induction args generalizing M with
  | nil => rfl
  | cons a as ih => simp [psubst, ih]

theorem psubst_absList (σ : V → TTerm S F V) (σs : List (Ty S)) (M : TTerm S F V) :
    (absList σs M).psubst σ = absList σs (M.psubst σ) := by
  induction σs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem fvVars_bvar [DecidableEq V] (i : ℕ) : (bvar i : TTerm S F V).fvVars = ∅ := rfl
@[simp] theorem fvVars_fun [DecidableEq V] (f : F) :
    (fvar (.inl f) : TTerm S F V).fvVars = ∅ := rfl
@[simp] theorem fvVars_var [DecidableEq V] (x : V) :
    (fvar (.inr x) : TTerm S F V).fvVars = {x} := rfl
@[simp] theorem fvVars_abs [DecidableEq V] (σ : Ty S) (M : TTerm S F V) :
    (abs σ M).fvVars = M.fvVars := rfl
@[simp] theorem fvVars_app [DecidableEq V] (M N : TTerm S F V) :
    (app M N).fvVars = M.fvVars ∪ N.fvVars := rfl

@[simp] theorem fvVars_absList [DecidableEq V] (σs : List (Ty S)) (M : TTerm S F V) :
    (absList σs M).fvVars = M.fvVars := by
  induction σs with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem mem_fvVars_iff [DecidableEq F] [DecidableEq V] (t : TTerm S F V) (x : V) :
    x ∈ t.fvVars ↔ Sum.inr x ∈ t.fv := by
  induction t with
  | bvar _ => simp [fv]
  | fvar h =>
    cases h with
    | inl f => simp [fv]
    | inr y => simp [fv]
  | abs _ M ih => simpa [fv] using ih
  | app M N ihM ihN => simp [fv, ihM, ihN]

theorem mem_fvVars_multiApp [DecidableEq V] {x : V} {M : TTerm S F V}
    {args : List (TTerm S F V)} :
    x ∈ (M.multiApp args).fvVars ↔ x ∈ M.fvVars ∨ ∃ a ∈ args, x ∈ a.fvVars := by
  induction args generalizing M with
  | nil => simp
  | cons a as ih =>
    simp only [multiApp_cons, ih, fvVars_app, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

theorem fvVars_openRec_subset [DecidableEq V] (t u : TTerm S F V) (k : ℕ) :
    (t.openRec k u).fvVars ⊆ t.fvVars ∪ u.fvVars := by
  induction t generalizing k with
  | bvar j => simp only [openRec]; split <;> simp
  | fvar h => cases h <;> simp [openRec]
  | abs _ M ih => simpa [openRec] using ih (k + 1)
  | app M N ihM ihN =>
    intro x hx
    simp only [openRec, fvVars_app, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · have := ihM k hx; simp only [Finset.mem_union] at this; tauto
    · have := ihN k hx; simp only [Finset.mem_union] at this; tauto

theorem fvVars_subset_openRec [DecidableEq V] (t u : TTerm S F V) (k : ℕ) :
    t.fvVars ⊆ (t.openRec k u).fvVars := by
  induction t generalizing k with
  | bvar _ => simp
  | fvar h => cases h <;> simp [openRec]
  | abs _ M ih => simpa [openRec] using ih (k + 1)
  | app M N ihM ihN =>
    intro x hx
    simp only [openRec, fvVars_app, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (ihM k hx)
    · exact Or.inr (ihN k hx)

theorem fvVars_shift [DecidableEq V] (c d : ℕ) (t : TTerm S F V) :
    (t.shift c d).fvVars = t.fvVars := by
  induction t generalizing c with
  | bvar _ => simp only [shift]; split <;> rfl
  | fvar _ => rfl
  | abs _ M ih => exact ih (c + 1)
  | app M N ihM ihN => simp [shift, ihM, ihN]

theorem fv_closeRec [DecidableEq F] [DecidableEq V] (k : ℕ) (h : F ⊕ V) (t : TTerm S F V) :
    (t.closeRec k h).fv = t.fv.erase h := by
  induction t generalizing k with
  | bvar _ => simp [closeRec, fv]
  | fvar h' =>
    simp only [closeRec]
    by_cases heq : h = h'
    · subst heq; simp [fv]
    · simp [heq, fv, Finset.erase_eq_of_notMem]
  | abs _ M ih => exact ih (k + 1)
  | app M N ihM ihN => simp [closeRec, fv, ihM, ihN, Finset.erase_union_distrib]

theorem fvVars_closeRec_var [DecidableEq F] [DecidableEq V] (k : ℕ) (x : V) (t : TTerm S F V) :
    (t.closeRec k (.inr x)).fvVars = t.fvVars.erase x := by
  ext y
  rw [mem_fvVars_iff, fv_closeRec, Finset.mem_erase, Finset.mem_erase, mem_fvVars_iff]
  simp

theorem openRec_closeRec_of_notMem [DecidableEq F] [DecidableEq V] (k : ℕ) (h : F ⊕ V)
    (t : TTerm S F V) (hn : h ∉ t.fv) :
    (t.openRec k (.fvar h)).closeRec k h = t := by
  induction t generalizing k with
  | bvar i =>
    simp only [openRec]
    split
    · subst_vars; simp [closeRec]
    · rfl
  | fvar h' =>
    have hne : h ≠ h' := by
      intro heq; subst heq; exact hn (by simp)
    simp [hne]
  | abs _ M ih => simp [ih (k + 1) hn]
  | app M N ihM ihN =>
    simp only [fv_app, Finset.mem_union, not_or] at hn
    simp [ihM k hn.1, ihN k hn.2]

theorem open_close_of_notMem [DecidableEq F] [DecidableEq V] (h : F ⊕ V) (t : TTerm S F V)
    (hn : h ∉ t.fv) : (t.open' (.fvar h)).close h = t :=
  openRec_closeRec_of_notMem 0 h t hn

theorem open_injective [DecidableEq F] [DecidableEq V] (h : F ⊕ V) {M₁ M₂ : TTerm S F V}
    (h₁ : h ∉ M₁.fv) (h₂ : h ∉ M₂.fv) (heq : M₁.open' (.fvar h) = M₂.open' (.fvar h)) :
    M₁ = M₂ := by
  rw [← open_close_of_notMem h M₁ h₁, ← open_close_of_notMem h M₂ h₂, heq]

theorem open_injective_var [DecidableEq V] (x : V) {M₁ M₂ : TTerm S F V}
    (h₁ : x ∉ M₁.fvVars) (h₂ : x ∉ M₂.fvVars)
    (heq : M₁.open' (.fvar (.inr x)) = M₂.open' (.fvar (.inr x))) : M₁ = M₂ := by
  classical
  exact open_injective (.inr x) (by rwa [← mem_fvVars_iff]) (by rwa [← mem_fvVars_iff]) heq

theorem closeRec_openRec_eq_psubst [DecidableEq F] [DecidableEq V] (k : ℕ) (x : V)
    {M u : TTerm S F V} (hM : M.LcAt k = true) :
    (M.closeRec k (.inr x)).openRec k u = M.substVar x u := by
  induction M generalizing k with
  | bvar i =>
    simp only [LcAt, decide_eq_true_eq] at hM
    have hne : k ≠ i := by omega
    simp [hne]
  | fvar h =>
    cases h with
    | inl f => simp
    | inr y =>
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
  | abs _ M ih =>
    simp [ih (k + 1) hM]
  | app M N ihM ihN =>
    simp only [LcAt, Bool.and_eq_true] at hM
    simp [ihM k hM.1, ihN k hM.2]

theorem psubst_id (t : TTerm S F V) : t.psubst (fun x ↦ .fvar (.inr x)) = t := by
  induction t with
  | bvar _ => rfl
  | fvar h => cases h <;> rfl
  | abs _ _ ih => simp [psubst, ih]
  | app _ _ ihM ihN => simp [psubst, ihM, ihN]

theorem close_open_var [DecidableEq F] [DecidableEq V] (x : V) {M : TTerm S F V} (hM : M.LC) :
    (M.close (.inr x)).open' (.fvar (.inr x)) = M := by
  rw [close, open', closeRec_openRec_eq_psubst 0 x hM]
  have hfn : (fun y ↦ if y = x then (fvar (.inr x) : TTerm S F V) else fvar (.inr y)) =
      (fun y ↦ fvar (.inr y)) := by
    funext y; split <;> simp_all
  rw [substVar, hfn, psubst_id]

theorem psubst_congr {σ₁ σ₂ : V → TTerm S F V} {t : TTerm S F V} [DecidableEq V]
    (h : ∀ x ∈ t.fvVars, σ₁ x = σ₂ x) : t.psubst σ₁ = t.psubst σ₂ := by
  induction t with
  | bvar _ => rfl
  | fvar head =>
    cases head with
    | inl _ => rfl
    | inr x => exact h x (by simp)
  | abs _ _ ih => simp [psubst, ih h]
  | app M N ihM ihN =>
    simp only [psubst]
    rw [ihM (fun x hx ↦ h x (by simp [hx])), ihN (fun x hx ↦ h x (by simp [hx]))]

theorem psubst_eq_self_of_id [DecidableEq V] {σ : V → TTerm S F V} {t : TTerm S F V}
    (h : ∀ x ∈ t.fvVars, σ x = .fvar (.inr x)) : t.psubst σ = t := by
  rw [psubst_congr h, psubst_id]

theorem psubst_comp (σ₁ σ₂ : V → TTerm S F V) (t : TTerm S F V) :
    (t.psubst σ₁).psubst σ₂ = t.psubst (fun x ↦ (σ₁ x).psubst σ₂) := by
  induction t with
  | bvar _ => rfl
  | fvar h => cases h <;> rfl
  | abs _ _ ih => simp [psubst, ih]
  | app _ _ ihM ihN => simp [psubst, ihM, ihN]

theorem psubst_lcAt {σ : V → TTerm S F V} (hσ : ∀ x, (σ x).LC) {k : ℕ} {t : TTerm S F V}
    (ht : t.LcAt k = true) : (t.psubst σ).LcAt k = true := by
  induction t generalizing k with
  | bvar _ => exact ht
  | fvar h =>
    cases h with
    | inl _ => rfl
    | inr x => exact lcAt_le (Nat.zero_le k) (hσ x)
  | abs _ _ ih => exact ih ht
  | app M N ihM ihN =>
    simp only [LcAt, Bool.and_eq_true] at ht
    simp [ihM ht.1, ihN ht.2]

theorem psubst_lc {σ : V → TTerm S F V} (hσ : ∀ x, (σ x).LC) {t : TTerm S F V} (ht : t.LC) :
    (t.psubst σ).LC :=
  psubst_lcAt hσ ht

theorem psubst_openRec (σ : V → TTerm S F V) (hσ : ∀ x, (σ x).LC) (k : ℕ) (u t : TTerm S F V) :
    (t.openRec k u).psubst σ = (t.psubst σ).openRec k (u.psubst σ) := by
  induction t generalizing k with
  | bvar i => simp only [openRec, psubst]; split <;> rfl
  | fvar h =>
    cases h with
    | inl _ => rfl
    | inr x => simp [openRec, psubst, openRec_eq_of_lc (hσ x)]
  | abs _ _ ih => simp [openRec, psubst, ih (k + 1)]
  | app M N ihM ihN => simp [openRec, psubst, ihM k, ihN k]

theorem psubst_open (σ : V → TTerm S F V) (hσ : ∀ x, (σ x).LC) (M u : TTerm S F V) :
    (M.open' u).psubst σ = (M.psubst σ).open' (u.psubst σ) :=
  psubst_openRec σ hσ 0 u M

theorem psubst_open_var (σ : V → TTerm S F V) (hσ : ∀ x, (σ x).LC) (x : V)
    (hx : σ x = .fvar (.inr x)) (M : TTerm S F V) :
    (M.open' (.fvar (.inr x))).psubst σ = (M.psubst σ).open' (.fvar (.inr x)) := by
  rw [psubst_open σ hσ M (.fvar (.inr x)), psubst, hx]

theorem openRec_eq_substVar_openRec [DecidableEq V] (k : ℕ) (x : V) {M u : TTerm S F V}
    (hx : x ∉ M.fvVars) :
    M.openRec k u = (M.openRec k (.fvar (.inr x))).substVar x u := by
  induction M generalizing k with
  | bvar i =>
    simp only [openRec]
    split
    · simp [substVar, psubst]
    · rfl
  | fvar h =>
    cases h with
    | inl _ => rfl
    | inr y =>
      have hne : y ≠ x := fun heq ↦ hx (by simp [heq])
      simp [hne]
  | abs _ _ ih => simp [ih (k + 1) hx]
  | app M N ihM ihN =>
    simp only [fvVars_app, Finset.mem_union, not_or] at hx
    simp [ihM k hx.1, ihN k hx.2]

theorem open_eq_substVar_open [DecidableEq V] (x : V) {M u : TTerm S F V} (hx : x ∉ M.fvVars) :
    M.open' u = (M.open' (.fvar (.inr x))).substVar x u :=
  openRec_eq_substVar_openRec 0 x hx

theorem substVar_open_var [DecidableEq V] {x y : V} (hne : x ≠ y) {u : TTerm S F V} (hu : u.LC)
    (M : TTerm S F V) :
    (M.open' (.fvar (.inr y))).substVar x u = (M.substVar x u).open' (.fvar (.inr y)) := by
  refine psubst_open_var _ (fun z ↦ ?_) y (by simp [Ne.symm hne]) M
  split
  · exact hu
  · exact lc_fvar _

theorem swap_openRec {i j : ℕ} (hne : i ≠ j) {u₁ u₂ : TTerm S F V} (h₁ : u₁.LC) (h₂ : u₂.LC)
    (M : TTerm S F V) :
    (M.openRec j u₂).openRec i u₁ = (M.openRec i u₁).openRec j u₂ := by
  induction M generalizing i j with
  | bvar k =>
    simp only [openRec]
    by_cases hjk : j = k
    · subst hjk
      simp [hne, openRec_eq_of_lc h₂]
    · by_cases hik : i = k
      · subst hik
        simp [hjk, openRec_eq_of_lc h₁]
      · simp [hjk, hik]
  | fvar _ => rfl
  | abs _ M ih =>
    simp [openRec, ih (i := i + 1) (j := j + 1) (by omega)]
  | app M N ihM ihN =>
    simp [openRec, ihM hne, ihN hne]

theorem psubst_shift (σ : V → TTerm S F V) (hσ : ∀ x, (σ x).LC) (c d : ℕ) (t : TTerm S F V) :
    (t.shift c d).psubst σ = (t.psubst σ).shift c d := by
  induction t generalizing c with
  | bvar i => simp only [shift, psubst]; split <;> rfl
  | fvar h =>
    cases h with
    | inl _ => rfl
    | inr x =>
      simp only [shift, psubst]
      exact (shift_eq_of_lcAt (lcAt_le (Nat.zero_le c) (hσ x))).symm
  | abs _ M ih => simp [shift, psubst, ih (c + 1)]
  | app M N ihM ihN => simp [shift, psubst, ihM c, ihN c]

theorem erase_substVar [DecidableEq F] [DecidableEq V] (M : TTerm S F V) (x : V)
    (u : TTerm S F V) :
    (M.substVar x u).erase = M.erase[(Sum.inr x : F ⊕ V) := u.erase] := by
  induction M with
  | bvar _ => rfl
  | fvar h =>
    cases h with
    | inl f => simp [substVar, psubst, Term.subst_fvar]
    | inr y =>
      by_cases hxy : x = y
      · subst hxy; simp [substVar, psubst, Term.subst_fvar]
      · simp [substVar, psubst, Term.subst_fvar, hxy, Ne.symm hxy]
  | abs _ M ih =>
    simp only [substVar, psubst, erase_abs, Term.subst_abs]
    exact congrArg Term.abs ih
  | app M N ihM ihN =>
    simp only [substVar, psubst, erase_app, Term.subst_app]
    exact congrArg₂ Term.app ihM ihN

theorem open_eq_of_lc {t : TTerm S F V} (ht : t.LC) (u : TTerm S F V) : t.open' u = t :=
  openRec_eq_of_lc ht 0 u

theorem open_app_bvar_zero {M : TTerm S F V} (hM : M.LC) (u : TTerm S F V) :
    (M.app (.bvar 0)).open' u = M.app u := by
  simp [open_eq_of_lc hM]

theorem lc_abs_app_bvar_zero {σ : Ty S} {M : TTerm S F V} (hM : M.LC) :
    (abs σ (M.app (.bvar 0))).LC := by
  simp [LC, lcAt_le (Nat.zero_le 1) hM]

theorem fvVars_close_var [DecidableEq F] [DecidableEq V] (M : TTerm S F V) (x : V) :
    (M.close (.inr x)).fvVars = M.fvVars.erase x :=
  fvVars_closeRec_var 0 x M

theorem fvVars_open_subset [DecidableEq V] (M u : TTerm S F V) :
    (M.open' u).fvVars ⊆ M.fvVars ∪ u.fvVars :=
  fvVars_openRec_subset M u 0

theorem size_closeRec [DecidableEq F] [DecidableEq V] (t : TTerm S F V) (k : ℕ) (h : F ⊕ V) :
    (t.closeRec k h).size = t.size := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar _ => simp only [closeRec_fvar]; split_ifs <;> rfl
  | abs _ _ ih => simp [ih]
  | app _ _ ihM ihN => simp [ihM, ihN]

theorem size_close [DecidableEq F] [DecidableEq V] (t : TTerm S F V) (h : F ⊕ V) :
    (t.close h).size = t.size :=
  size_closeRec t 0 h

theorem close_open_eq_psubst [DecidableEq F] [DecidableEq V] (x : V) {M u : TTerm S F V}
    (hM : M.LC) :
    (M.close (.inr x)).open' u = M.psubst (fun z ↦ if z = x then u else .fvar (.inr z)) :=
  closeRec_openRec_eq_psubst 0 x hM

theorem close_open_eq_substVar [DecidableEq F] [DecidableEq V] (x : V) {M u : TTerm S F V}
    (hM : M.LC) :
    (M.close (.inr x)).open' u = M.substVar x u :=
  closeRec_openRec_eq_psubst 0 x hM

theorem substVar_multiApp [DecidableEq V] (M : TTerm S F V) (args : List (TTerm S F V)) (x : V)
    (u : TTerm S F V) :
    (M.multiApp args).substVar x u = (M.substVar x u).multiApp (args.map (·.substVar x u)) :=
  psubst_multiApp _ M args

theorem shift_openRec_fvar (t : TTerm S F V) (c k : ℕ) (h : F ⊕ V) (hck : c ≤ k) :
    (t.shift c 1).openRec (k + 1) (.fvar h) = (t.openRec k (.fvar h)).shift c 1 := by
  induction t generalizing c k with
  | bvar i =>
    simp only [shift_bvar, openRec_bvar]
    by_cases hic : i < c
    · have hne1 : k + 1 ≠ i := by omega
      have hne2 : k ≠ i := by omega
      simp [hic, hne1, hne2]
    · by_cases hki : k = i
      · subst hki; simp [hic]
      · simp [hic, hki]
  | fvar _ => rfl
  | abs _ _ ih => simp [ih (c + 1) (k + 1) (by omega)]
  | app _ _ ihM ihN => simp [ihM c k hck, ihN c k hck]

end TTerm

end Papers.arxiv_2606_25448
