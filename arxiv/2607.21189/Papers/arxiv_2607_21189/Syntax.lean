module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_21189.SyntaxDefs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Basic

/-!
# GLP Substitutions, Renamings, Writer MGU, and Reduction

This module formalizes Section 2.2 substitution, renaming, writer MGU, and goal/clause reduction
machinery (`def:writers-assignment`, `def:glp-renaming`, `def:writer-mgu`, `def:glp-reduction`,
`main.tex:263-284`) of Ehud Shapiro,
*GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`).

## Main definitions

- `WriterAssign`, `ReaderAssign`, `WriterSubst`, `ReaderSubst`, `HasPairCompletion`:
  GLP writer/reader assignments, substitutions, and pair completions (`def:writers-assignment`).
- `GLPRenaming`, `HasVarInCommon`, `VarsApart`: GLP variable renaming and renaming apart
  (`def:glp-renaming`).
- `MoreGeneralWriterSubst`, `IsWriterMGU`: writers-only most general unifier (`def:writer-mgu`).
- `GLPReduction`, `CanReduceWith`: GLP goal/clause reduction (`def:glp-reduction`).
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder Language

universe u v w z

/-! ### Substitutions and Assignments (Definition 2.6, `def:writers-assignment`) -/

/-- A single GLP writer assignment `X := T`, where `X ∈ V`, `T ∉ V`, satisfying SO
(Definition 2.6, `def:writers-assignment`). -/
structure WriterAssign (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Target writer variable `X`. -/
  var : V
  /-- Assigned term `T`. -/
  term : L.Term (GLPVar V)
  /-- `T` is not a bare writer variable (`T ∉ V`). -/
  not_writer : isWriterTerm term = false
  /-- `X := T` satisfies SO (every variable occurs at most once in `X` and `T` jointly). -/
  so : (GLPVar.writer var :: termVars term).Nodup

/-- A single GLP reader assignment `X? := T`, where `X? ∈ V?`, `T ∉ V`, satisfying SO
(Definition 2.6, `def:writers-assignment`). -/
structure ReaderAssign (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Target reader's base variable `X` (representing `X?`). -/
  var : V
  /-- Assigned term `T`. -/
  term : L.Term (GLPVar V)
  /-- `T` is not a bare writer variable (`T ∉ V`). -/
  not_writer : isWriterTerm term = false
  /-- `X? := T` satisfies SO. -/
  so : (GLPVar.reader var :: termVars term).Nodup

/-- The readers counterpart `X? := T` of a writer assignment `X := T` when `X? ∉ T`. -/
@[expose] def WriterAssign.toReaderAssign {L : Language.{u, v}} {V : Type w}
    (a : WriterAssign L V) (hnot : GLPVar.reader a.var ∉ termVars a.term) : ReaderAssign L V :=
  ⟨a.var, a.term, a.not_writer, List.nodup_cons.mpr ⟨hnot, (List.nodup_cons.mp a.so).2⟩⟩

/-- The writers counterpart `X := T` of a reader assignment `X? := T` when `X ∉ T`. -/
@[expose] def ReaderAssign.toWriterAssign {L : Language.{u, v}} {V : Type w}
    (a : ReaderAssign L V) (hnot : GLPVar.writer a.var ∉ termVars a.term) : WriterAssign L V :=
  ⟨a.var, a.term, a.not_writer, List.nodup_cons.mpr ⟨hnot, (List.nodup_cons.mp a.so).2⟩⟩

/-- A GLP writers substitution is a finite set (represented as a duplicate-free list) of
writer assignments that jointly satisfy SO (Definition 2.6, `def:writers-assignment`). -/
structure WriterSubst (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- List of `(X, T)` bindings. -/
  bindings : List (V × L.Term (GLPVar V))
  /-- Every RHS `T` is not a bare writer variable. -/
  not_writer : ∀ p ∈ bindings, isWriterTerm p.2 = false
  /-- The writer assignments jointly satisfy SO: all LHS writers and RHS variable occurrences
  together have no duplicates. -/
  joint_so : (bindings.flatMap fun p => GLPVar.writer p.1 :: termVars p.2).Nodup

namespace WriterSubst

variable {L : Language.{u, v}} {V : Type w}

/-- The empty writers substitution. -/
@[expose] def empty : WriterSubst L V :=
  ⟨[], by simp, by simp⟩

@[simp] theorem bindings_empty : (empty (L := L) (V := V)).bindings = [] := rfl

/-- The list of writer variables in the domain of `σ`. -/
@[expose] def dom (σ : WriterSubst L V) : List V :=
  σ.bindings.map Prod.fst

@[simp] theorem dom_empty : (empty (L := L) (V := V)).dom = [] := rfl

@[simp] theorem dom_mk (b : List (V × L.Term (GLPVar V))) (h1 h2) :
    (WriterSubst.mk b h1 h2).dom = b.map Prod.fst := rfl

theorem mem_dom_iff {σ : WriterSubst L V} {x : V} :
    x ∈ σ.dom ↔ ∃ t, (x, t) ∈ σ.bindings := by
  simp only [dom, List.mem_map]
  exact ⟨fun ⟨⟨y, t⟩, hm, hy⟩ => hy ▸ ⟨t, hm⟩, fun ⟨t, hm⟩ => ⟨(x, t), hm, rfl⟩⟩

theorem dom_eq_map_fst (σ : WriterSubst L V) :
    σ.dom = σ.bindings.map Prod.fst := rfl

theorem dom_nodup (σ : WriterSubst L V) : σ.dom.Nodup := by
  have hsub : (σ.bindings.map fun p => GLPVar.writer p.1).Sublist
      (σ.bindings.flatMap fun p => GLPVar.writer p.1 :: termVars p.2) := by
    induction σ.bindings with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append]
      exact List.Sublist.cons_cons _ (List.Sublist.trans ih (List.sublist_append_right _ _))
  have hnod : (σ.bindings.map fun p => GLPVar.writer p.1).Nodup := σ.joint_so.sublist hsub
  have heq : (σ.bindings.map fun p => GLPVar.writer p.1) = σ.dom.map GLPVar.writer := by
    simp [dom, List.map_map]
  rw [heq] at hnod
  exact hnod.of_map GLPVar.writer

/-- Lookup a writer binding in `σ`. -/
@[expose] def lookup [DecidableEq V] (σ : WriterSubst L V) (x : V) :
    Option (L.Term (GLPVar V)) :=
  (σ.bindings.find? (fun p => p.1 == x)).map Prod.snd

theorem lookup_eq_some_iff [DecidableEq V] (σ : WriterSubst L V) (x : V)
    (t : L.Term (GLPVar V)) :
    σ.lookup x = some t ↔ (x, t) ∈ σ.bindings := by
  constructor
  · intro h
    simp only [lookup, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨y, s⟩, hfind, rfl⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have heq : y = x := by simpa using List.find?_some hfind
    subst heq
    exact hmem
  · intro hmem
    have hnd := σ.dom_nodup
    unfold dom at hnd
    have hisSome : (σ.bindings.find? (fun p => p.1 == x)).isSome = true :=
      List.find?_isSome.mpr ⟨(x, t), hmem, by simp⟩
    obtain ⟨⟨y, s⟩, hfind⟩ := Option.isSome_iff_exists.mp hisSome
    have hyx : y = x := by simpa using List.find?_some hfind
    subst hyx
    have hys : (y, s) ∈ σ.bindings := List.mem_of_find?_eq_some hfind
    have hst : s = t := by
      have : ∀ l : List (V × L.Term (GLPVar V)), (l.map Prod.fst).Nodup →
          (y, s) ∈ l → (y, t) ∈ l → s = t := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          intro hnd' hs ht
          rw [List.map_cons, List.nodup_cons] at hnd'
          rcases List.mem_cons.mp hs with rfl | hs'
          · rcases List.mem_cons.mp ht with hEq | ht'
            · exact (Prod.mk.inj hEq).2.symm
            · exact False.elim (hnd'.1 (List.mem_map.mpr ⟨(y, t), ht', rfl⟩))
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact False.elim (hnd'.1 (List.mem_map.mpr ⟨(y, s), hs', rfl⟩))
            · exact ih hnd'.2 hs' ht'
      exact this σ.bindings hnd hys hmem
    simp [lookup, hfind, hst]

theorem lookup_eq_none_iff [DecidableEq V] (σ : WriterSubst L V) (x : V) :
    σ.lookup x = none ↔ x ∉ σ.dom := by
  constructor
  · intro h hx
    rw [dom, List.mem_map] at hx
    rcases hx with ⟨⟨y, t⟩, hmem, rfl⟩
    have := (σ.lookup_eq_some_iff y t).mpr hmem
    rw [h] at this
    cases this
  · intro hx
    cases h : σ.lookup x with
    | none => rfl
    | some t =>
      have hmem := (σ.lookup_eq_some_iff x t).mp h
      exact False.elim (hx (List.mem_map.mpr ⟨(x, t), hmem, rfl⟩))

/-- The substitution function `GLPVar V → L.Term (GLPVar V)` induced by a writers
substitution `σ` (acting only on writers; readers are fixed). -/
@[expose] def toFun [DecidableEq V] (σ : WriterSubst L V) :
    GLPVar V → L.Term (GLPVar V)
  | .writer x => (σ.lookup x).getD (Term.var (.writer x))
  | .reader x => Term.var (.reader x)

@[simp] theorem toFun_reader [DecidableEq V] (σ : WriterSubst L V) (x : V) :
    σ.toFun (.reader x) = Term.var (.reader x) := rfl

theorem toFun_writer_of_mem [DecidableEq V] {σ : WriterSubst L V} {x : V}
    {t : L.Term (GLPVar V)} (h : (x, t) ∈ σ.bindings) :
    σ.toFun (.writer x) = t := by
  simp [toFun, (σ.lookup_eq_some_iff x t).mpr h]

theorem toFun_writer_of_not_mem [DecidableEq V] {σ : WriterSubst L V} {x : V}
    (h : x ∉ σ.dom) :
    σ.toFun (.writer x) = Term.var (.writer x) := by
  simp [toFun, (σ.lookup_eq_none_iff x).mpr h]

@[simp] theorem toFun_empty [DecidableEq V] :
    (empty (L := L) (V := V)).toFun = Term.var := by
  funext v
  cases v <;> rfl

theorem not_mem_rhs_of_mem_dom {σ : WriterSubst L V} {x y : V} {t : L.Term (GLPVar V)}
    (hx : x ∈ σ.dom) (hy : (y, t) ∈ σ.bindings) :
    GLPVar.writer x ∉ termVars t := by
  intro hmem
  rw [dom, List.mem_map] at hx
  rcases hx with ⟨⟨x', s⟩, hxmem, rfl⟩
  have hflat := σ.joint_so
  -- Find distinct positions or same binding in `σ.bindings`
  have aux : ∀ l : List (V × L.Term (GLPVar V)),
      (l.flatMap fun p => GLPVar.writer p.1 :: termVars p.2).Nodup →
      (x', s) ∈ l → (y, t) ∈ l → GLPVar.writer x' ∈ termVars t → False := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      intro hnd hx' hy' hxt
      rw [List.flatMap_cons, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
      rcases List.mem_cons.mp hx' with rfl | hxtl
      · rcases List.mem_cons.mp hy' with hEq | hytl
        · cases hEq
          exact hnd.1 (List.mem_append_left _ hxt)
        · have hmemtl : GLPVar.writer x' ∈
              tl.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) :=
            List.mem_flatMap.mpr ⟨(y, t), hytl, List.mem_cons_of_mem _ hxt⟩
          exact hnd.1 (List.mem_append_right _ hmemtl)
      · rcases List.mem_cons.mp hy' with rfl | hytl
        · have hmemtl : GLPVar.writer x' ∈
              tl.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) :=
            List.mem_flatMap.mpr ⟨(x', s), hxtl, List.mem_cons_self⟩
          exact hnd.2.2.2 _ hxt _ hmemtl rfl
        · exact ih hnd.2.2.1 hxtl hytl hxt
  exact aux σ.bindings hflat hxmem hy hmem

/-- Restrict a writers substitution by removing a writer `w` from its domain. -/
def erase [DecidableEq V] (σ : WriterSubst L V) (w : V) : WriterSubst L V where
  bindings := σ.bindings.filter (fun p => p.1 != w)
  not_writer := fun p hp => σ.not_writer p (List.mem_of_mem_filter hp)
  joint_so := σ.joint_so.sublist (List.Sublist.flatMap List.filter_sublist _)

theorem erase_bindings [DecidableEq V] (σ : WriterSubst L V) (w x : V)
    (t : L.Term (GLPVar V)) :
    (x, t) ∈ (σ.erase w).bindings ↔ (x, t) ∈ σ.bindings ∧ x ≠ w := by
  simp [erase]

theorem erase_sublist [DecidableEq V] (σ : WriterSubst L V) (w : V) :
    (σ.erase w).bindings.Sublist σ.bindings :=
  List.filter_sublist

theorem erase_dom_mem [DecidableEq V] (σ : WriterSubst L V) (w x : V) :
    x ∈ (σ.erase w).dom ↔ x ∈ σ.dom ∧ x ≠ w := by
  simp only [erase, dom, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hmem, hne⟩, rfl⟩
    exact ⟨⟨(y, t), hmem, rfl⟩, hne⟩
  · rintro ⟨⟨⟨y, t⟩, hmem, rfl⟩, hne⟩
    exact ⟨(y, t), ⟨hmem, hne⟩, rfl⟩

/-- Restrict a writers substitution to bindings whose LHS writer satisfies a predicate `p`. -/
def filterDom (σ : WriterSubst L V) (p : V → Bool) : WriterSubst L V where
  bindings := σ.bindings.filter (fun b => p b.1)
  not_writer := fun b hb => σ.not_writer b (List.mem_of_mem_filter hb)
  joint_so := σ.joint_so.sublist (List.Sublist.flatMap List.filter_sublist _)

theorem filterDom_bindings (σ : WriterSubst L V) (p : V → Bool) (x : V)
    (t : L.Term (GLPVar V)) :
    (x, t) ∈ (σ.filterDom p).bindings ↔ (x, t) ∈ σ.bindings ∧ p x = true := by
  simp [filterDom]

end WriterSubst

/-- A GLP readers substitution represented as a partial map `V → Option (L.Term (GLPVar V))`
associating readers `X?` to non-writer terms `T`. In cGLP runs, reader substitutions accumulate
via composition `σ ∘ σ̂?`, while in maGLP runs individual assignments `{X? := T}` are removed
upon communication. -/
structure ReaderSubst (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Partial map sending `X` to the term `T` assigned to `X?`. -/
  map : V → Option (L.Term (GLPVar V))
  /-- Every assigned term is not a bare writer variable (`T ∉ V`). -/
  not_writer : ∀ x t, map x = some t → isWriterTerm t = false

namespace ReaderSubst

variable {L : Language.{u, v}} {V : Type w}

/-- The empty readers substitution. -/
@[expose] def empty : ReaderSubst L V :=
  ⟨fun _ => none, by simp⟩

@[simp] theorem empty_map (x : V) : (empty (L := L) (V := V)).map x = none := rfl

/-- A singleton readers substitution `{X? := T}`. -/
@[expose] def single [DecidableEq V] (x : V) (t : L.Term (GLPVar V))
    (hnot : isWriterTerm t = false) : ReaderSubst L V where
  map := fun y => if y = x then some t else none
  not_writer := by
    intro y s h
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hnot
    · simp only [hy, ↓reduceIte, reduceCtorEq] at h

@[simp] theorem single_map_self [DecidableEq V] (x : V) (t : L.Term (GLPVar V))
    (hnot : isWriterTerm t = false) :
    (single x t hnot).map x = some t := by
  simp [single]

theorem single_map_of_ne [DecidableEq V] {x y : V} (hy : y ≠ x) (t : L.Term (GLPVar V))
    (hnot : isWriterTerm t = false) :
    (single x t hnot).map y = none := by
  simp [single, hy]

/-- The substitution function `GLPVar V → L.Term (GLPVar V)` induced by a readers
substitution `σ` (acting only on readers; writers are fixed). -/
@[expose] def toFun (σ : ReaderSubst L V) : GLPVar V → L.Term (GLPVar V)
  | .writer x => Term.var (.writer x)
  | .reader x => (σ.map x).getD (Term.var (.reader x))

@[simp] theorem toFun_single_reader_self [DecidableEq V] (x : V) (t : L.Term (GLPVar V))
    (hnot : isWriterTerm t = false) :
    (single x t hnot).toFun (.reader x) = t := by
  simp [toFun, single]

theorem toFun_single_reader_of_ne [DecidableEq V] {x y : V} (hy : y ≠ x) (t : L.Term (GLPVar V))
    (hnot : isWriterTerm t = false) :
    (single x t hnot).toFun (.reader y) = Term.var (.reader y) := by
  simp [toFun, single, hy]

@[simp] theorem toFun_writer (σ : ReaderSubst L V) (x : V) :
    σ.toFun (.writer x) = Term.var (.writer x) := rfl

theorem toFun_reader_eq (σ : ReaderSubst L V) (x : V) :
    σ.toFun (.reader x) = (σ.map x).getD (Term.var (.reader x)) := rfl

theorem toFun_reader_of_some {σ : ReaderSubst L V} {x : V} {t : L.Term (GLPVar V)}
    (h : σ.map x = some t) :
    σ.toFun (.reader x) = t := by
  simp [toFun, h]

theorem toFun_reader_of_none {σ : ReaderSubst L V} {x : V} (h : σ.map x = none) :
    σ.toFun (.reader x) = Term.var (.reader x) := by
  simp [toFun, h]

@[simp] theorem toFun_empty :
    (empty (L := L) (V := V)).toFun = Term.var := by
  funext v
  cases v <;> rfl

/-- Applying a readers substitution preserves non-writer terms. -/
theorem isWriterTerm_subst_reader (σ : ReaderSubst L V) {t : L.Term (GLPVar V)}
    (h : isWriterTerm t = false) :
    isWriterTerm (t.subst σ.toFun) = false := by
  cases t with
  | var v =>
    cases v with
    | writer x => simp at h
    | reader x =>
      simp only [Term.subst, toFun]
      cases hm : σ.map x with
      | none => rfl
      | some s => exact σ.not_writer x s hm
  | func f ts => rfl

/-- Composition `σ ∘ τ` of two readers substitutions (in postfix LP convention:
`t (σ ∘ τ) = (t σ) τ`). -/
def comp (σ τ : ReaderSubst L V) : ReaderSubst L V where
  map := fun x =>
    match σ.map x with
    | some t => some (t.subst τ.toFun)
    | none => τ.map x
  not_writer := by
    intro x s h
    cases hm : σ.map x with
    | some t =>
      rw [hm] at h
      cases h
      exact isWriterTerm_subst_reader τ (σ.not_writer x t hm)
    | none =>
      rw [hm] at h
      exact τ.not_writer x s h

theorem toFun_comp (σ τ : ReaderSubst L V) (v : GLPVar V) :
    (σ.comp τ).toFun v = (σ.toFun v).subst τ.toFun := by
  cases v with
  | writer x => rfl
  | reader x =>
    simp only [comp, toFun]
    cases hm : σ.map x with
    | some t => rfl
    | none => rfl

theorem subst_comp_term (σ τ : ReaderSubst L V) (t : L.Term (GLPVar V)) :
    t.subst (σ.comp τ).toFun = (t.subst σ.toFun).subst τ.toFun := by
  rw [subst_subst_term]
  congr 1
  funext v
  exact toFun_comp σ τ v

theorem comp_map_of_some {σ τ : ReaderSubst L V} {x : V} {t : L.Term (GLPVar V)}
    (h : σ.map x = some t) :
    (σ.comp τ).map x = some (t.subst τ.toFun) := by
  simp [comp, h]

theorem comp_map_of_none {σ τ : ReaderSubst L V} {x : V} (h : σ.map x = none) :
    (σ.comp τ).map x = τ.map x := by
  simp [comp, h]

/-- Remove a single reader assignment `X?` from a readers substitution (`σ \ {X? := T}`). -/
def erase [DecidableEq V] (σ : ReaderSubst L V) (x : V) : ReaderSubst L V where
  map := fun y => if y = x then none else σ.map y
  not_writer := by
    intro y s h
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte, reduceCtorEq] at h
    · simp only [hy, ↓reduceIte] at h
      exact σ.not_writer y s h

@[simp] theorem erase_map_self [DecidableEq V] (σ : ReaderSubst L V) (x : V) :
    (σ.erase x).map x = none := by
  simp [erase]

theorem erase_map_of_ne [DecidableEq V] (σ : ReaderSubst L V) {x y : V} (hy : y ≠ x) :
    (σ.erase x).map y = σ.map y := by
  simp [erase, hy]

theorem toFun_erase_reader_of_ne [DecidableEq V] (σ : ReaderSubst L V) {x y : V} (hy : y ≠ x) :
    (σ.erase x).toFun (.reader y) = σ.toFun (.reader y) := by
  simp [toFun, erase, hy]

@[simp] theorem toFun_erase_reader_self [DecidableEq V] (σ : ReaderSubst L V) (x : V) :
    (σ.erase x).toFun (.reader x) = Term.var (.reader x) := by
  simp [toFun, erase]

/-- The readers counterpart `σ?` of a writers substitution `σ` (`X? σ? = X σ`,
Definition 2.6, `def:writers-assignment`). -/
def ofWriterSubst [DecidableEq V] (σ : WriterSubst L V) : ReaderSubst L V where
  map := σ.lookup
  not_writer := by
    intro x t h
    exact σ.not_writer (x, t) ((σ.lookup_eq_some_iff x t).mp h)

theorem ofWriterSubst_map [DecidableEq V] (σ : WriterSubst L V) (x : V) :
    (ofWriterSubst σ).map x = σ.lookup x := by
  rfl

/-- The writers counterpart `τ!` of a readers substitution `τ` (`X τ! = X? τ`,
Definition 2.6), viewed as a substitution function on `GLPVar V`. -/
@[expose] def writersCounterpartFun (τ : ReaderSubst L V) : GLPVar V → L.Term (GLPVar V)
  | .writer x => (τ.map x).getD (Term.var (.writer x))
  | .reader x => Term.var (.reader x)

/-- The union `σ ∪ σ!` of a readers substitution and its writers counterpart, acting on both
writers and readers (Definition 2.6). -/
@[expose] def pairUnionFun (σ : ReaderSubst L V) : GLPVar V → L.Term (GLPVar V)
  | .writer x => (σ.map x).getD (Term.var (.writer x))
  | .reader x => (σ.map x).getD (Term.var (.reader x))

/-- A substitution `θ : GLPVar V → L.Term (GLPVar V)` is a pair completion `σ⋆` of `σ`
(`σ ∪ σ!` applied to a fixed point, Definition 2.6) if it is a fixed point of `σ ∪ σ!`
that agrees on paired variables after erasing readers. -/
structure HasPairCompletion (σ : ReaderSubst L V) (θ : GLPVar V → L.Term (GLPVar V)) : Prop where
  /-- Every assignment `X? := T` in `σ` is satisfied as a fixed-point equation for `X?`. -/
  reader_eq : ∀ x t, σ.map x = some t → θ (.reader x) = t.subst θ
  /-- Every counterpart `X := T` in `σ!` is satisfied as a fixed-point equation for `X`. -/
  writer_eq : ∀ x t, σ.map x = some t → θ (.writer x) = t.subst θ
  /-- Unbound variables are mapped to themselves. -/
  unbound_reader : ∀ x, σ.map x = none → θ (.reader x) = Term.var (.reader x)
  /-- Unbound writer variables are mapped to themselves. -/
  unbound_writer : ∀ x, σ.map x = none → θ (.writer x) = Term.var (.writer x)

theorem HasPairCompletion.eraseReaders_eq {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : HasPairCompletion σ θ) (x : V) :
    eraseReadersTerm (θ (.reader x)) = eraseReadersTerm (θ (.writer x)) := by
  cases hm : σ.map x with
  | some t =>
    rw [h.reader_eq x t hm, h.writer_eq x t hm]
  | none =>
    rw [h.unbound_reader x hm, h.unbound_writer x hm]
    rfl

theorem HasPairCompletion.eraseReaders_subst {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : HasPairCompletion σ θ) (t : L.Term (GLPVar V)) :
    eraseReadersTerm (t.subst θ) =
      (eraseReadersTerm t).subst (fun x => eraseReadersTerm (θ (.writer x))) := by
  induction t with
  | var v =>
    cases v with
    | writer x => rfl
    | reader x =>
      simpa [eraseReadersTerm_eq_relabel] using h.eraseReaders_eq x
  | func f ts ih =>
    simp only [Term.subst, eraseReadersTerm_func]
    congr 1
    funext i
    exact ih i

theorem HasPairCompletion.eraseReaders_atom_subst {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : HasPairCompletion σ θ) (a : Atom L (GLPVar V)) :
    (a.subst θ).eraseReaders =
      a.eraseReaders.subst (fun x => eraseReadersTerm (θ (.writer x))) := by
  cases a with
  | mk n r args =>
    simp only [Atom.subst_mk, Atom.eraseReaders_mk, Atom.mk.injEq, heq_eq_eq, true_and]
    funext i
    exact h.eraseReaders_subst (args i)

theorem HasPairCompletion.subst_self_of_mem {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : HasPairCompletion σ θ)
    {x : V} {t : L.Term (GLPVar V)} (hm : σ.map x = some t) [DecidableEq V]
    (a : Atom L (GLPVar V)) :
    (a.subst (single x t (σ.not_writer x t hm)).toFun).subst θ = a.subst θ := by
  rw [Atom.subst_subst]
  apply Atom.subst_congr
  intro v _
  cases v with
  | writer y => rfl
  | reader y =>
    by_cases hy : y = x
    · subst hy
      rw [toFun_single_reader_self]
      exact (h.reader_eq y t hm).symm
    · rw [toFun_single_reader_of_ne hy]
      rfl

end ReaderSubst

/-! ### GLP Renamings and Renaming Apart (Definition 2.7, `def:glp-renaming`) -/

/-- A GLP renaming is an injective map `ρ : GLPVar V → GLPVar V` preserving writers and
commuting with pairing: `ρ(X) ∈ V` and `ρ(X?) = (ρ(X))?`
(Definition 2.7, `def:glp-renaming`). -/
structure GLPRenaming (V : Type w) : Type w where
  /-- Underlying injective renaming on base variables `V`. -/
  onBase : V → V
  /-- Injectivity on `V`. -/
  injective : Function.Injective onBase

namespace GLPRenaming

variable {V : Type w}

/-- Action of a GLP renaming on `GLPVar V`. -/
@[expose] def apply (ρ : GLPRenaming V) : GLPVar V → GLPVar V
  | .writer x => .writer (ρ.onBase x)
  | .reader x => .reader (ρ.onBase x)

theorem apply_injective (ρ : GLPRenaming V) : Function.Injective ρ.apply := by
  intro a b h
  cases a <;> cases b <;> simp only [apply, reduceCtorEq, GLPVar.writer.injEq,
    GLPVar.reader.injEq] at h
  · exact congrArg GLPVar.writer (ρ.injective h)
  · exact congrArg GLPVar.reader (ρ.injective h)

@[simp] theorem apply_writer (ρ : GLPRenaming V) (x : V) :
    ρ.apply (.writer x) = .writer (ρ.onBase x) := rfl

@[simp] theorem apply_reader (ρ : GLPRenaming V) (x : V) :
    ρ.apply (.reader x) = .reader (ρ.onBase x) := rfl

@[simp] theorem apply_pair (ρ : GLPRenaming V) (v : GLPVar V) :
    ρ.apply v.pair = (ρ.apply v).pair := by
  cases v <;> rfl

@[simp] theorem base_apply (ρ : GLPRenaming V) (v : GLPVar V) :
    (ρ.apply v).base = ρ.onBase v.base := by
  cases v <;> rfl

/-- The identity GLP renaming. -/
@[expose] def id : GLPRenaming V := ⟨_root_.id, Function.injective_id⟩

/-- Renaming a clause preserves SRSW. -/
theorem clause_srsw {L : Language.{u, v}} (ρ : GLPRenaming V) {c : Clause L (GLPVar V)}
    (hc : c.SatisfiesSRSW) :
    (c.relabel ρ.apply).SatisfiesSRSW := by
  rw [Clause.satisfiesSRSW_iff]
  constructor
  · rw [Clause.satisfiesSO_iff, Clause.vars_relabel]
    exact ((Clause.satisfiesSO_iff _).mp hc.so).map ρ.apply_injective
  · intro v
    rw [Clause.vars_relabel, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.pair, (hc.paired w).mp hw, ρ.apply_pair w⟩
    · rintro ⟨w, hw, hEq⟩
      refine ⟨w.pair, (hc.paired w).mp hw, ?_⟩
      have := congrArg GLPVar.pair hEq
      simpa [GLPRenaming.apply_pair] using this

end GLPRenaming

/-- Two variable lists have a variable in common if some base variable `X ∈ V` occurs
(either as writer `X` or reader `X?`) in both (Definition 2.7, `def:glp-renaming`). -/
def HasVarInCommon {V : Type w} (vs₁ vs₂ : List (GLPVar V)) : Prop :=
  ∃ x : V, (GLPVar.writer x ∈ vs₁ ∨ GLPVar.reader x ∈ vs₁) ∧
           (GLPVar.writer x ∈ vs₂ ∨ GLPVar.reader x ∈ vs₂)

/-- `vs₁` and `vs₂` are apart (have no variable in common, Definition 2.7). -/
def VarsApart {V : Type w} (vs₁ vs₂ : List (GLPVar V)) : Prop :=
  ¬ HasVarInCommon vs₁ vs₂

theorem varsApart_iff {V : Type w} (vs₁ vs₂ : List (GLPVar V)) :
    VarsApart vs₁ vs₂ ↔ ∀ v₁ ∈ vs₁, ∀ v₂ ∈ vs₂, v₁.base ≠ v₂.base := by
  constructor
  · intro h v₁ hv₁ v₂ hv₂ heq
    apply h
    refine ⟨v₁.base, ?_, ?_⟩
    · cases v₁ with
      | writer x => exact Or.inl hv₁
      | reader x => exact Or.inr hv₁
    · rw [heq]
      cases v₂ with
      | writer x => exact Or.inl hv₂
      | reader x => exact Or.inr hv₂
  · intro h ⟨x, h₁, h₂⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact h _ h₁ _ h₂ rfl
    · exact h _ h₁ _ h₂ rfl
    · exact h _ h₁ _ h₂ rfl
    · exact h _ h₁ _ h₂ rfl

theorem varsApart_symm {V : Type w} {vs₁ vs₂ : List (GLPVar V)}
    (h : VarsApart vs₁ vs₂) : VarsApart vs₂ vs₁ := by
  rw [varsApart_iff] at h ⊢
  intro v₂ hv₂ v₁ hv₁ heq
  exact h v₁ hv₁ v₂ hv₂ heq.symm

theorem varsApart_disjoint {V : Type w} {vs₁ vs₂ : List (GLPVar V)}
    (h : VarsApart vs₁ vs₂) : vs₁.Disjoint vs₂ := by
  rw [varsApart_iff] at h
  intro v hv₁ hv₂
  exact h v hv₁ v hv₂ rfl

/-! ### Writer MGU and GLP Goal/Clause Reduction (Definitions 2.8 & 2.9) -/

/-- A writers substitution `σ` is more general than `τ` if `τ` factors through `σ` via some
writers substitution `θ` (Definition 2.8). -/
def MoreGeneralWriterSubst {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (σ τ : WriterSubst L V) : Prop :=
  ∃ θ : WriterSubst L V, ∀ v : GLPVar V, (σ.toFun v).subst θ.toFun = τ.toFun v

theorem moreGeneralWriterSubst_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (σ τ : WriterSubst L V) :
    MoreGeneralWriterSubst σ τ ↔
      ∃ θ : WriterSubst L V, ∀ v : GLPVar V, (σ.toFun v).subst θ.toFun = τ.toFun v :=
  Iff.rfl

/-- Given two GLP unit goals `A` and `H`, a writer mgu is a writers substitution `σ` such
that `A σ = H σ` and `σ` is most general among all such writers substitutions
(Definition 2.8, `def:writer-mgu`). -/
def IsWriterMGU {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (a h : Atom L (GLPVar V)) (σ : WriterSubst L V) : Prop :=
  a.subst σ.toFun = h.subst σ.toFun ∧
  ∀ τ : WriterSubst L V, a.subst τ.toFun = h.subst τ.toFun → MoreGeneralWriterSubst σ τ

theorem IsWriterMGU.unifies {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {a h : Atom L (GLPVar V)} {σ : WriterSubst L V} (hm : IsWriterMGU a h σ) :
    a.subst σ.toFun = h.subst σ.toFun := hm.1

theorem IsWriterMGU.most_general {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {a h : Atom L (GLPVar V)} {σ : WriterSubst L V} (hm : IsWriterMGU a h σ)
    {τ : WriterSubst L V} (ht : a.subst τ.toFun = h.subst τ.toFun) :
    MoreGeneralWriterSubst σ τ := hm.2 τ ht

theorem isWriterMGU_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (a h : Atom L (GLPVar V)) (σ : WriterSubst L V) :
    IsWriterMGU a h σ ↔
      a.subst σ.toFun = h.subst σ.toFun ∧
      ∀ τ : WriterSubst L V, a.subst τ.toFun = h.subst τ.toFun → MoreGeneralWriterSubst σ τ :=
  Iff.rfl

/-- Given GLP unit goal `A` and clause `C`, the GLP reduction of `A` with `C` succeeds with
result `(B, σ)` if there is a GLP renaming `ρ` renaming `C` apart from `A` with
`H :- B = C ρ` such that `σ` is a writer mgu of `A` and `H`
(Definition 2.9, `def:glp-reduction`). -/
def GLPReduction {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (a : Atom L (GLPVar V)) (c : Clause L (GLPVar V))
    (b : Goal L (GLPVar V)) (σ : WriterSubst L V) : Prop :=
  ∃ ρ : GLPRenaming V,
    VarsApart (c.relabel ρ.apply).vars a.vars ∧
    (c.relabel ρ.apply).body = b ∧
    IsWriterMGU a (c.relabel ρ.apply).head σ

theorem glpReduction_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (a : Atom L (GLPVar V)) (c : Clause L (GLPVar V))
    (b : Goal L (GLPVar V)) (σ : WriterSubst L V) :
    GLPReduction a c b σ ↔
      ∃ ρ : GLPRenaming V,
        VarsApart (c.relabel ρ.apply).vars a.vars ∧
        (c.relabel ρ.apply).body = b ∧
        IsWriterMGU a (c.relabel ρ.apply).head σ :=
  Iff.rfl

/-- Predicates stating that unit goal `A` can reduce with clause `C` (Definition 2.9). -/
def CanReduceWith {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (a : Atom L (GLPVar V)) (c : Clause L (GLPVar V)) : Prop :=
  ∃ b σ, GLPReduction a c b σ

theorem canReduceWith_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (a : Atom L (GLPVar V)) (c : Clause L (GLPVar V)) :
    CanReduceWith a c ↔ ∃ b σ, GLPReduction a c b σ := Iff.rfl

/-! ### Key Structural Properties of Writer MGUs under SO -/

section WriterMGUProperties

variable {L : Language.{u, v}} {V : Type w} [DecidableEq V]

/-- Every writer in the domain of a writer MGU `σ` of `A` and `H` must occur as a writer in
`A` or in `H`. -/
theorem WriterSubst.mem_dom_of_isWriterMGU {a h : Atom L (GLPVar V)}
    {σ : WriterSubst L V} (hmgu : IsWriterMGU a h σ) {x : V} (hx : x ∈ σ.dom) :
    GLPVar.writer x ∈ a.vars ∨ GLPVar.writer x ∈ h.vars := by
  by_contra hnot
  push Not at hnot
  have hnotA := hnot.1
  have hnotH := hnot.2
  -- Restrict `σ` by erasing `x`; it still unifies `a` and `h`.
  let σ₀ := σ.erase x
  have hagree : ∀ v : GLPVar V, v ≠ .writer x → σ₀.toFun v = σ.toFun v := by
    intro v hv
    cases v with
    | reader y => rfl
    | writer y =>
      have hyx : y ≠ x := fun hEq => hv (congrArg GLPVar.writer hEq)
      simp only [WriterSubst.toFun]
      cases hl : σ.lookup y with
      | none =>
        have hnone : σ₀.lookup y = none := by
          rw [WriterSubst.lookup_eq_none_iff]
          intro hy0
          exact ((σ.lookup_eq_none_iff y).mp hl) ((σ.erase_dom_mem x y).mp hy0).1
        rw [hnone]
      | some t =>
        have hmem := (σ.lookup_eq_some_iff y t).mp hl
        have hmem0 : (y, t) ∈ σ₀.bindings := by
          simp [σ₀, WriterSubst.erase, hmem, hyx]
        rw [(σ₀.lookup_eq_some_iff y t).mpr hmem0]
  have ha0 : a.subst σ₀.toFun = a.subst σ.toFun :=
    Atom.subst_congr (fun v hv => hagree v (fun hEq => hnotA (hEq ▸ hv)))
  have hh0 : h.subst σ₀.toFun = h.subst σ.toFun :=
    Atom.subst_congr (fun v hv => hagree v (fun hEq => hnotH (hEq ▸ hv)))
  have hunif0 : a.subst σ₀.toFun = h.subst σ₀.toFun := by
    rw [ha0, hh0, hmgu.1]
  obtain ⟨θ, hθ⟩ := hmgu.2 σ₀ hunif0
  have hxEq := hθ (.writer x)
  have hx0 : σ₀.toFun (.writer x) = Term.var (.writer x) := by
    apply WriterSubst.toFun_writer_of_not_mem
    intro hmem
    exact ((σ.erase_dom_mem x x).mp hmem).2 rfl
  rw [hx0] at hxEq
  rw [WriterSubst.dom, List.mem_map] at hx
  rcases hx with ⟨⟨y, t⟩, hmem, rfl⟩
  rw [WriterSubst.toFun_writer_of_mem hmem] at hxEq
  have hnw := σ.not_writer (y, t) hmem
  cases t with
  | var v =>
    cases v with
    | writer z => simp at hnw
    | reader z => simp [Term.subst] at hxEq
  | func f ts => simp [Term.subst] at hxEq

/-- In any writer unifier `σ` of variable-disjoint atoms `A` and `H`, every variable occurring
in `σ(x)` for `x ∈ dom(σ)` occurs in `A` or in `H`. -/
theorem WriterSubst.mem_vars_of_unifier_rhs {a h : Atom L (GLPVar V)}
    {σ : WriterSubst L V} (hunif : a.subst σ.toFun = h.subst σ.toFun)
    (hapart : VarsApart a.vars h.vars)
    {x : V} {t : L.Term (GLPVar V)} (hxt : (x, t) ∈ σ.bindings)
    (hxAH : GLPVar.writer x ∈ a.vars ∨ GLPVar.writer x ∈ h.vars)
    {v : GLPVar V} (hv : v ∈ termVars t) :
    v ∈ a.vars ∨ v ∈ h.vars := by
  by_contra hnot
  push Not at hnot
  -- Show `v` occurs in both `a.subst σ` and `h.subst σ`, forcing a second binding in `σ`
  have hvars_eq : (a.subst σ.toFun).vars = (h.subst σ.toFun).vars := congrArg Atom.vars hunif
  -- Helper: if `v` is in `(e.subst σ).vars` and `v ∉ e.vars`, then some writer `y ∈ e.vars`
  -- has `(y, s) ∈ σ.bindings` with `v ∈ termVars s`.
  have find_writer : ∀ (e : Atom L (GLPVar V)),
      v ∈ (e.subst σ.toFun).vars → v ∉ e.vars →
      ∃ y s, GLPVar.writer y ∈ e.vars ∧ (y, s) ∈ σ.bindings ∧ v ∈ termVars s := by
    intro e hve hne
    rw [Atom.vars_subst, List.mem_flatMap] at hve
    rcases hve with ⟨w, hw, hvw⟩
    cases w with
    | reader r =>
      simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton] at hvw
      subst hvw
      exact False.elim (hne hw)
    | writer y =>
      cases hl : σ.lookup y with
      | none =>
        rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff y).mp hl),
          termVars_var, List.mem_singleton] at hvw
        subst hvw
        exact False.elim (hne hw)
      | some s =>
        have hmem := (σ.lookup_eq_some_iff y s).mp hl
        rw [WriterSubst.toFun_writer_of_mem hmem] at hvw
        exact ⟨y, s, hw, hmem, hvw⟩
  -- Helper: two distinct bindings in `σ.bindings` cannot both contain `v` in their RHS.
  have unique_rhs : ∀ {y₁ y₂ : V} {s₁ s₂ : L.Term (GLPVar V)},
      (y₁, s₁) ∈ σ.bindings → (y₂, s₂) ∈ σ.bindings →
      v ∈ termVars s₁ → v ∈ termVars s₂ → y₁ = y₂ := by
    intro y₁ y₂ s₁ s₂ h₁ h₂ hv₁ hv₂
    by_contra hne
    have aux : ∀ l : List (V × L.Term (GLPVar V)),
        (l.flatMap fun p => GLPVar.writer p.1 :: termVars p.2).Nodup →
        (y₁, s₁) ∈ l → (y₂, s₂) ∈ l → y₁ ≠ y₂ →
        v ∈ termVars s₁ → v ∈ termVars s₂ → False := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        intro hnd hm₁ hm₂ hne' hv₁' hv₂'
        rw [List.flatMap_cons, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
        rcases List.mem_cons.mp hm₁ with rfl | hm₁'
        · rcases List.mem_cons.mp hm₂ with hEq | hm₂'
          · exact hne' (Prod.mk.inj hEq).1.symm
          · exact hnd.2.2.2 _ hv₁' _
              (List.mem_flatMap.mpr ⟨(y₂, s₂), hm₂', List.mem_cons_of_mem _ hv₂'⟩) rfl
        · rcases List.mem_cons.mp hm₂ with rfl | hm₂'
          · exact hnd.2.2.2 _ hv₂' _
              (List.mem_flatMap.mpr ⟨(y₁, s₁), hm₁', List.mem_cons_of_mem _ hv₁'⟩) rfl
          · exact ih hnd.2.2.1 hm₁' hm₂' hne' hv₁' hv₂'
    exact aux σ.bindings σ.joint_so h₁ h₂ hne hv₁ hv₂
  rcases hxAH with hxA | hxH
  · have hvA : v ∈ (a.subst σ.toFun).vars := by
      rw [Atom.vars_subst, List.mem_flatMap]
      exact ⟨.writer x, hxA, by rw [WriterSubst.toFun_writer_of_mem hxt]; exact hv⟩
    rw [hvars_eq] at hvA
    obtain ⟨y, s, hyH, hys, hvs⟩ := find_writer h hvA hnot.2
    have hxy := unique_rhs hxt hys hv hvs
    subst hxy
    exact varsApart_disjoint hapart hxA hyH
  · have hvH : v ∈ (h.subst σ.toFun).vars := by
      rw [Atom.vars_subst, List.mem_flatMap]
      exact ⟨.writer x, hxH, by rw [WriterSubst.toFun_writer_of_mem hxt]; exact hv⟩
    rw [← hvars_eq] at hvH
    obtain ⟨y, s, hyA, hys, hvs⟩ := find_writer a hvH hnot.1
    have hxy := unique_rhs hxt hys hv hvs
    subst hxy
    exact varsApart_disjoint hapart hyA hxH

/-- Even stronger: if `x ∈ writers(A)` and `(x, t) ∈ σ.bindings` for a writer unifier of
variable-disjoint `A` and `H`, then every variable in `t` belongs to `H` (and symmetrically
for `x ∈ writers(H)`). -/
theorem WriterSubst.rhs_subset_other_of_unifier {a h : Atom L (GLPVar V)}
    {σ : WriterSubst L V} (hunif : a.subst σ.toFun = h.subst σ.toFun)
    (hapart : VarsApart a.vars h.vars)
    {x : V} {t : L.Term (GLPVar V)} (hxt : (x, t) ∈ σ.bindings)
    {v : GLPVar V} (hv : v ∈ termVars t) :
    (GLPVar.writer x ∈ a.vars → v ∈ h.vars) ∧
    (GLPVar.writer x ∈ h.vars → v ∈ a.vars) := by
  have hvars_eq : (a.subst σ.toFun).vars = (h.subst σ.toFun).vars := congrArg Atom.vars hunif
  have unique_rhs : ∀ {y₁ y₂ : V} {s₁ s₂ : L.Term (GLPVar V)},
      (y₁, s₁) ∈ σ.bindings → (y₂, s₂) ∈ σ.bindings →
      v ∈ termVars s₁ → v ∈ termVars s₂ → y₁ = y₂ := by
    intro y₁ y₂ s₁ s₂ h₁ h₂ hv₁ hv₂
    by_contra hne
    have aux : ∀ l : List (V × L.Term (GLPVar V)),
        (l.flatMap fun p => GLPVar.writer p.1 :: termVars p.2).Nodup →
        (y₁, s₁) ∈ l → (y₂, s₂) ∈ l → y₁ ≠ y₂ →
        v ∈ termVars s₁ → v ∈ termVars s₂ → False := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        intro hnd hm₁ hm₂ hne' hv₁' hv₂'
        rw [List.flatMap_cons, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
        rcases List.mem_cons.mp hm₁ with rfl | hm₁'
        · rcases List.mem_cons.mp hm₂ with hEq | hm₂'
          · exact hne' (Prod.mk.inj hEq).1.symm
          · exact hnd.2.2.2 _ hv₁' _
              (List.mem_flatMap.mpr ⟨(y₂, s₂), hm₂', List.mem_cons_of_mem _ hv₂'⟩) rfl
        · rcases List.mem_cons.mp hm₂ with rfl | hm₂'
          · exact hnd.2.2.2 _ hv₂' _
              (List.mem_flatMap.mpr ⟨(y₁, s₁), hm₁', List.mem_cons_of_mem _ hv₁'⟩) rfl
          · exact ih hnd.2.2.1 hm₁' hm₂' hne' hv₁' hv₂'
    exact aux σ.bindings σ.joint_so h₁ h₂ hne hv₁ hv₂
  constructor
  · intro hxA
    by_contra hvH
    have hvSub : v ∈ (h.subst σ.toFun).vars := by
      rw [← hvars_eq, Atom.vars_subst, List.mem_flatMap]
      exact ⟨.writer x, hxA, by rw [WriterSubst.toFun_writer_of_mem hxt]; exact hv⟩
    rw [Atom.vars_subst, List.mem_flatMap] at hvSub
    rcases hvSub with ⟨w, hwH, hvw⟩
    cases w with
    | reader r =>
      simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton] at hvw
      subst hvw; exact hvH hwH
    | writer y =>
      cases hl : σ.lookup y with
      | none =>
        rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff y).mp hl),
          termVars_var, List.mem_singleton] at hvw
        subst hvw; exact hvH hwH
      | some s =>
        have hys := (σ.lookup_eq_some_iff y s).mp hl
        rw [WriterSubst.toFun_writer_of_mem hys] at hvw
        have hxy := unique_rhs hxt hys hv hvw
        subst hxy
        exact varsApart_disjoint hapart hxA hwH
  · intro hxH
    by_contra hvA
    have hvSub : v ∈ (a.subst σ.toFun).vars := by
      rw [hvars_eq, Atom.vars_subst, List.mem_flatMap]
      exact ⟨.writer x, hxH, by rw [WriterSubst.toFun_writer_of_mem hxt]; exact hv⟩
    rw [Atom.vars_subst, List.mem_flatMap] at hvSub
    rcases hvSub with ⟨w, hwA, hvw⟩
    cases w with
    | reader r =>
      simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton] at hvw
      subst hvw; exact hvA hwA
    | writer y =>
      cases hl : σ.lookup y with
      | none =>
        rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff y).mp hl),
          termVars_var, List.mem_singleton] at hvw
        subst hvw; exact hvA hwA
      | some s =>
        have hys := (σ.lookup_eq_some_iff y s).mp hl
        rw [WriterSubst.toFun_writer_of_mem hys] at hvw
        have hxy := unique_rhs hxt hys hv hvw
        subst hxy
        exact varsApart_disjoint hapart hwA hxH

end WriterMGUProperties

/-! ### Term Matching Algorithm (Section 2.2, `main.tex:344`) -/

section TermMatching

variable {L : Language.{u, v}} {V : Type w} [DecidableEq V] [∀ n, DecidableEq (L.Functions n)]

/-- Recursive term-matching traversal for SO GLP terms (`main.tex:344`): collects writer
assignments `(X, T)` with `T ∉ V` by traversing two terms simultaneously. -/
def termMatch : L.Term (GLPVar V) → L.Term (GLPVar V) →
    Option (List (V × L.Term (GLPVar V)))
  | Term.var (.writer x), t₂ =>
    if isWriterTerm t₂ = false then some [(x, t₂)] else none
  | t₁, Term.var (.writer y) =>
    if isWriterTerm t₁ = false then some [(y, t₁)] else none
  | Term.var (.reader x), Term.var (.reader y) =>
    if x = y then some [] else none
  | @Term.func _ _ n₁ f₁ ts₁, @Term.func _ _ n₂ f₂ ts₂ =>
    if h : n₁ = n₂ then
      if f₁ = h ▸ f₂ then
        (List.finRange n₁).foldlM
          (fun acc i => (termMatch (ts₁ i) (ts₂ (Fin.cast h i))).map (acc ++ ·)) []
      else none
    else none
  | _, _ => none

/-- Matching two unit goals `A` and `H` via `termMatch`. -/
def atomMatch [∀ n, DecidableEq (L.Relations n)]
    (a h : Atom L (GLPVar V)) : Option (List (V × L.Term (GLPVar V))) :=
  if hn : a.arity = h.arity then
    if a.rel = hn ▸ h.rel then
      (List.finRange a.arity).foldlM
        (fun acc i => (termMatch (a.args i) (h.args (Fin.cast hn i))).map (acc ++ ·)) []
    else none
  else none

end TermMatching

end Papers.arxiv_2607_21189
