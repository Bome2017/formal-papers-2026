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

public import Papers.arxiv_2607_21189.AsyncCGLP
public import Papers.arxiv_2607_21189.MaGLP

import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Lifted cGLP System `L` and SRSW `network` Clauses (Section 3.3)

This module constructs the lifted cGLP system `L` described in Section 3.3 (`main.tex:487`) of
Ehud Shapiro, *GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI*
(`arXiv:2607.21189`), for any finite set of agents `P` enumerated by `enum : Fin n ≃ P` and any
GLP program `M`:

- `LiftedLang`: extends `MaGLPLang` with the `(2 * n)`-ary relation symbol `network` holding each
  agent's paired `(netOut?, netIn)` channels.
- `LiftedVar` (`AgentVar Ag V ⊕ ℕ`) and `LiftedId` (`(Ag × Id) ⊕ ℕ`): disjoint variable and
  goal-identifier spaces guaranteeing infinitely many fresh `network` variables and identifiers
  without adding `[Infinite]` hypotheses on `V` or `Id`.
- `coldcallWriterClause` and `coldcallValClause`: 100% SRSW GLP clauses defining `network` for
  every ordered pair `(i, j)` (`i ≠ j`), handling both bare-writer and non-writer Cold-call
  payloads with exact writer MGUs and zero first-clause priority conflicts.
- `liftedProgram`: `M'` = `M` lifted into `LiftedLang` augmented with `networkClauses`.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Lifted Language, Variables, and Identifiers -/

/-- Relation symbols of the lifted cGLP language `L` for `n` agents: all `MaGLPRel` symbols plus
the `(2 * n)`-ary `network` predicate (`main.tex:487`). -/
inductive LiftedRel (AppRel : ℕ → Type v) (n : ℕ) : ℕ → Type v
  | base {k : ℕ} (r : MaGLPRel AppRel k) : LiftedRel AppRel n k
  | network : LiftedRel AppRel n (2 * n)

/-- First-order language of the lifted cGLP system `L` for `n` agents. -/
@[expose] def LiftedLang (Ag : Type u) (AppFn : ℕ → Type u) (AppRel : ℕ → Type v) (n : ℕ) :
    Language.{u, v} where
  Functions := MaGLPFn Ag AppFn
  Relations := LiftedRel AppRel n

/-- Base variables of the lifted system: `Sum.inl v` for agent variables and `Sum.inr k` for
fresh `network` clause variables. -/
abbrev LiftedVar (Ag : Type u) (V : Type w) := AgentVar Ag V ⊕ ℕ

/-- Goal identifiers of the lifted system: `Sum.inl (p, id)` for agent `p`'s local goal `id`,
and `Sum.inr k` for the `network` goal's identifiers. -/
abbrev LiftedId (Ag : Type u) (Id : Type z) := (Ag × Id) ⊕ ℕ

section LiftOps

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {n : ℕ}

/-- Lift a `GLPVar` under a base-variable map. -/
@[expose] def GLPVar.map {α β : Type*} (f : α → β) : GLPVar α → GLPVar β
  | .writer x => .writer (f x)
  | .reader x => .reader (f x)

@[simp] theorem GLPVar.map_writer {α β : Type*} (f : α → β) (x : α) :
    GLPVar.map f (.writer x) = .writer (f x) := rfl

@[simp] theorem GLPVar.map_reader {α β : Type*} (f : α → β) (x : α) :
    GLPVar.map f (.reader x) = .reader (f x) := rfl

theorem GLPVar.map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (GLPVar.map f) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂
  · simp only [GLPVar.map, GLPVar.writer.injEq] at h
    exact congrArg GLPVar.writer (hf h)
  · cases h
  · cases h
  · simp only [GLPVar.map, GLPVar.reader.injEq] at h
    exact congrArg GLPVar.reader (hf h)

theorem GLPVar.map_base {α β : Type*} (f : α → β) (v : GLPVar α) :
    (GLPVar.map f v).base = f v.base := by
  cases v <;> rfl

/-- Lift a `MaGLPLang` term into `LiftedLang` while mapping variables by `f`. -/
@[expose] def liftTermMap {α β : Type*} (f : α → β) :
    (MaGLPLang Ag AppFn AppRel).Term α → (LiftedLang Ag AppFn AppRel n).Term β
  | .var v => .var (f v)
  | .func g ts => .func g (fun i => liftTermMap f (ts i))

@[simp] theorem liftTermMap_var {α β : Type*} (f : α → β) (v : α) :
    liftTermMap (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (n := n) f (Term.var v) =
      Term.var (f v) := rfl

@[simp] theorem liftTermMap_func {α β : Type*} {k : ℕ} (f : α → β)
    (g : (MaGLPLang Ag AppFn AppRel).Functions k)
    (ts : Fin k → (MaGLPLang Ag AppFn AppRel).Term α) :
    liftTermMap (n := n) f (Term.func g ts) =
      Term.func (L := LiftedLang Ag AppFn AppRel n) g (fun i => liftTermMap f (ts i)) := rfl

/-- Inverse projection from `LiftedLang` terms back to `MaGLPLang` terms (identical function
symbols). -/
@[expose] def unliftTermMap {α β : Type*} (f : α → β) :
    (LiftedLang Ag AppFn AppRel n).Term α → (MaGLPLang Ag AppFn AppRel).Term β
  | .var v => .var (f v)
  | .func g ts => .func g (fun i => unliftTermMap f (ts i))

@[simp] theorem unliftTermMap_var {α β : Type*} (f : α → β) (v : α) :
    unliftTermMap (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (n := n) f (Term.var v) =
      Term.var (f v) := rfl

@[simp] theorem unliftTermMap_func {α β : Type*} {k : ℕ} (f : α → β)
    (g : (LiftedLang Ag AppFn AppRel n).Functions k)
    (ts : Fin k → (LiftedLang Ag AppFn AppRel n).Term α) :
    unliftTermMap f (Term.func g ts) =
      Term.func (L := MaGLPLang Ag AppFn AppRel) g (fun i => unliftTermMap f (ts i)) := rfl

/-- Canonical lifting of a `MaGLPLang` term over `GLPVar (AgentVar Ag V)` into `LiftedLang`. -/
@[expose] def liftTerm (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))) :
    (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)) :=
  liftTermMap (GLPVar.map Sum.inl) t

/-- Lift a `MaGLPLang` atom into `LiftedLang` via `LiftedRel.base`. -/
@[expose, simps] def liftAtomMap {α β : Type*} (f : α → β)
    (a : Atom (MaGLPLang Ag AppFn AppRel) α) : Atom (LiftedLang Ag AppFn AppRel n) β :=
  ⟨a.arity, LiftedRel.base a.rel, fun i => liftTermMap f (a.args i)⟩

@[simp] theorem liftAtomMap_mk {α β : Type*} (f : α → β) {k : ℕ}
    (r : (MaGLPLang Ag AppFn AppRel).Relations k)
    (args : Fin k → (MaGLPLang Ag AppFn AppRel).Term α) :
    liftAtomMap (n := n) f ⟨k, r, args⟩ =
      ⟨k, LiftedRel.base r, fun i => liftTermMap f (args i)⟩ := rfl

/-- Canonical lifting of a `MaGLPLang` atom into `LiftedLang`. -/
@[expose] def liftAtom (a : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))) :
    Atom (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) :=
  liftAtomMap (GLPVar.map Sum.inl) a

/-- Canonical lifting of a `MaGLPLang` clause into `LiftedLang`. -/
@[expose, simps] def liftClause
    (c : Clause (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))) :
    Clause (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) :=
  ⟨liftAtom c.head, c.body.map liftAtom⟩

theorem liftTermMap_vars {α β : Type*} (f : α → β)
    (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    termVars (liftTermMap (n := n) f t) = (termVars t).map f := by
  induction t with
  | var v => rfl
  | func g ts ih =>
    simp only [liftTermMap, termVars_func, List.map_flatMap]
    exact congrArg (fun h => (List.finRange _).flatMap h) (funext fun i => ih i)

theorem liftAtomMap_vars {α β : Type*} (f : α → β)
    (a : Atom (MaGLPLang Ag AppFn AppRel) α) :
    (liftAtomMap (n := n) f a).vars = a.vars.map f := by
  cases a with
  | mk k r args =>
    simp only [liftAtomMap, Atom.vars_mk, List.map_flatMap]
    exact congrArg (fun h => (List.finRange _).flatMap h)
      (funext fun i => liftTermMap_vars f (args i))

theorem liftTerm_isWriter (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))) :
    isWriterTerm (liftTerm (n := n) t) = isWriterTerm t := by
  cases t with
  | var v => cases v <;> rfl
  | func _ _ => rfl

theorem unliftTermMap_isWriter {α β : Type*} (f : α → β)
    (t : (LiftedLang Ag AppFn AppRel n).Term (GLPVar α)) :
    isWriterTerm (unliftTermMap (GLPVar.map f) t) = isWriterTerm t := by
  cases t with
  | var v => cases v <;> rfl
  | func _ _ => rfl

theorem liftTermMap_subst_eq {α β γ δ : Type*} (f : α → β) (h : γ → δ)
    (g₁ : α → (MaGLPLang Ag AppFn AppRel).Term γ)
    (g₂ : β → (LiftedLang Ag AppFn AppRel n).Term δ)
    (hcomm : ∀ a, g₂ (f a) = liftTermMap (n := n) h (g₁ a))
    (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    liftTermMap (n := n) h (t.subst g₁) = (liftTermMap (n := n) f t).subst g₂ := by
  induction t with
  | var a => exact (hcomm a).symm
  | func fn ts ih =>
    simp only [Term.subst, liftTermMap]
    congr 1; funext i; exact ih i

theorem unliftTermMap_liftTermMap {α β γ : Type*} (f : α → β) (g : β → γ)
    (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    unliftTermMap g (liftTermMap (n := n) f t) = t.relabel (g ∘ f) := by
  induction t with
  | var a => rfl
  | func fn ts ih =>
    simp only [liftTermMap, unliftTermMap, Term.relabel]
    congr 1; funext i; exact ih i

theorem unliftTermMap_subst_eq {α β γ δ : Type*} (f : α → β) (h : γ → δ)
    (g₁ : α → (LiftedLang Ag AppFn AppRel n).Term γ)
    (g₂ : β → (MaGLPLang Ag AppFn AppRel).Term δ)
    (hcomm : ∀ a, g₂ (f a) = unliftTermMap h (g₁ a))
    (t : (LiftedLang Ag AppFn AppRel n).Term α) :
    unliftTermMap h (t.subst g₁) = (unliftTermMap f t).subst g₂ := by
  induction t with
  | var a => exact (hcomm a).symm
  | func fn ts ih =>
    simp only [Term.subst, unliftTermMap]
    congr 1; funext i; exact ih i

theorem liftTermMap_relabel {α β γ : Type*} (f : α → β) (g : β → γ)
    (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    (liftTermMap (n := n) f t).relabel g = liftTermMap (n := n) (g ∘ f) t := by
  induction t with
  | var a => rfl
  | func fn ts ih =>
    simp only [liftTermMap, Term.relabel]
    congr 1; funext i; exact ih i

theorem liftAtomMap_relabel {α β γ : Type*} (f : α → β) (g : β → γ)
    (a : Atom (MaGLPLang Ag AppFn AppRel) α) :
    (liftAtomMap (n := n) f a).relabel g = liftAtomMap (n := n) (g ∘ f) a := by
  cases a with
  | mk k r args =>
    change Atom.mk k (LiftedRel.base r) (fun i => (liftTermMap f (args i)).relabel g) =
      Atom.mk k (LiftedRel.base r) (fun i => liftTermMap (g ∘ f) (args i))
    congr 1; funext i; exact liftTermMap_relabel f g (args i)

theorem liftAtomMap_subst {α β γ : Type*} (f : α → β)
    (σ : β → (LiftedLang Ag AppFn AppRel n).Term γ)
    (a : Atom (MaGLPLang Ag AppFn AppRel) α) :
    (liftAtomMap (n := n) f a).subst σ =
      ⟨a.arity, LiftedRel.base a.rel, fun i => (liftTermMap f (a.args i)).subst σ⟩ := by
  cases a; rfl

theorem liftClause_vars (c : Clause (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))) :
    (liftClause (n := n) c).vars = c.vars.map (GLPVar.map Sum.inl) := by
  cases c with
  | mk hd bd =>
    simp only [liftClause, Clause.vars_mk, goalVars_eq_flatMap, List.map_append, liftAtom,
      liftAtomMap_vars, List.flatMap_map, List.map_flatMap]

theorem liftClause_srsw {c : Clause (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))}
    (h : c.SatisfiesSRSW) : (liftClause (n := n) c).SatisfiesSRSW := by
  rw [Clause.satisfiesSRSW_iff]
  refine ⟨?_, ?_⟩
  · rw [Clause.satisfiesSO_iff, liftClause_vars]
    exact ((Clause.satisfiesSO_iff c).mp h.so).map (GLPVar.map_injective Sum.inl_injective)
  · intro v
    rw [liftClause_vars]
    constructor
    · intro hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      refine List.mem_map.mpr ⟨u.pair, (h.paired u).mp hu, ?_⟩
      cases u <;> rfl
    · intro hv
      rcases List.mem_map.mp hv with ⟨u, hu, hEq⟩
      refine List.mem_map.mpr ⟨u.pair, (h.paired u).mp hu, ?_⟩
      cases v <;> cases u <;>
        simp only [GLPVar.map_writer, GLPVar.map_reader, GLPVar.pair_writer,
          GLPVar.pair_reader] at hEq ⊢ <;> cases hEq <;> rfl

/-- Stream cons `[h | t]` in `LiftedLang` matching `mgCons`. -/
@[expose] def lfCons {α : Type*} (h t : (LiftedLang Ag AppFn AppRel n).Term α) :
    (LiftedLang Ag AppFn AppRel n).Term α :=
  Term.func MaGLPFn.cons ![h, t]

/-- Message envelope `msg(dest, payload)` in `LiftedLang` matching `mgMsg`. -/
@[expose] def lfMsg {α : Type*} (dest payload : (LiftedLang Ag AppFn AppRel n).Term α) :
    (LiftedLang Ag AppFn AppRel n).Term α :=
  Term.func MaGLPFn.msg ![dest, payload]

/-- Agent identifier constant in `LiftedLang` matching `mgAgentId`. -/
@[expose] def lfAgentId {α : Type*} (a : Ag) : (LiftedLang Ag AppFn AppRel n).Term α :=
  Term.func (MaGLPFn.agentId a) Fin.elim0

@[simp] theorem isWriterTerm_lfCons {W : Type*}
    (h t : (LiftedLang Ag AppFn AppRel n).Term (GLPVar W)) :
    isWriterTerm (lfCons h t) = false := rfl

@[simp] theorem isWriterTerm_lfMsg {W : Type*}
    (d p : (LiftedLang Ag AppFn AppRel n).Term (GLPVar W)) :
    isWriterTerm (lfMsg d p) = false := rfl

@[simp] theorem isWriterTerm_lfAgentId {W : Type*} (a : Ag) :
    isWriterTerm (lfAgentId (AppFn := AppFn) (AppRel := AppRel) (n := n) (α := GLPVar W) a) =
      false := rfl

theorem liftTermMap_mgCons {α β : Type*} (f : α → β)
    (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    liftTermMap (n := n) f (mgCons h t) = lfCons (liftTermMap f h) (liftTermMap f t) := by
  change Term.func (L := LiftedLang Ag AppFn AppRel n) MaGLPFn.cons
      (fun i => liftTermMap f (![h, t] i)) =
    Term.func (L := LiftedLang Ag AppFn AppRel n) MaGLPFn.cons ![liftTermMap f h, liftTermMap f t]
  congr 1; funext i; fin_cases i <;> rfl

theorem liftTermMap_mgMsg {α β : Type*} (f : α → β)
    (d p : (MaGLPLang Ag AppFn AppRel).Term α) :
    liftTermMap (n := n) f (mgMsg d p) = lfMsg (liftTermMap f d) (liftTermMap f p) := by
  change Term.func (L := LiftedLang Ag AppFn AppRel n) MaGLPFn.msg
      (fun i => liftTermMap f (![d, p] i)) =
    Term.func (L := LiftedLang Ag AppFn AppRel n) MaGLPFn.msg ![liftTermMap f d, liftTermMap f p]
  congr 1; funext i; fin_cases i <;> rfl

theorem liftTermMap_mgAgentId {α β : Type*} (f : α → β) (a : Ag) :
    liftTermMap (AppFn := AppFn) (AppRel := AppRel) (n := n) f (mgAgentId a) = lfAgentId a := by
  change Term.func (L := LiftedLang Ag AppFn AppRel n) (MaGLPFn.agentId a)
      (fun i => liftTermMap f (Fin.elim0 i)) =
    Term.func (L := LiftedLang Ag AppFn AppRel n) (MaGLPFn.agentId a) Fin.elim0
  congr 1; funext i; exact Fin.elim0 i

theorem termVars_lfCons {α : Type*} (h t : (LiftedLang Ag AppFn AppRel n).Term α) :
    termVars (lfCons h t) = termVars h ++ termVars t := by
  change termVars h ++ (termVars t ++ []) = termVars h ++ termVars t
  simp

theorem termVars_lfMsg {α : Type*} (d p : (LiftedLang Ag AppFn AppRel n).Term α) :
    termVars (lfMsg d p) = termVars d ++ termVars p := by
  change termVars d ++ (termVars p ++ []) = termVars d ++ termVars p
  simp

theorem termVars_lfAgentId {α : Type*} (a : Ag) :
    termVars (lfAgentId (AppFn := AppFn) (AppRel := AppRel) (n := n) (α := α) a) = [] := rfl

theorem subst_lfCons {α β : Type*} (f : α → (LiftedLang Ag AppFn AppRel n).Term β)
    (h t : (LiftedLang Ag AppFn AppRel n).Term α) :
    (lfCons h t).subst f = lfCons (h.subst f) (t.subst f) := by
  simp only [lfCons, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_lfMsg {α β : Type*} (f : α → (LiftedLang Ag AppFn AppRel n).Term β)
    (d p : (LiftedLang Ag AppFn AppRel n).Term α) :
    (lfMsg d p).subst f = lfMsg (d.subst f) (p.subst f) := by
  simp only [lfMsg, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_lfAgentId {α β : Type*} (f : α → (LiftedLang Ag AppFn AppRel n).Term β) (a : Ag) :
    (lfAgentId (AppFn := AppFn) (AppRel := AppRel) (n := n) a).subst f = lfAgentId a := by
  simp only [lfAgentId, Term.subst]; congr 1; funext i; exact Fin.elim0 i

theorem relabel_lfCons {α β : Type*} (f : α → β)
    (h t : (LiftedLang Ag AppFn AppRel n).Term α) :
    (lfCons h t).relabel f = lfCons (h.relabel f) (t.relabel f) := by
  simp only [lfCons, Term.relabel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_lfMsg {α β : Type*} (f : α → β)
    (d p : (LiftedLang Ag AppFn AppRel n).Term α) :
    (lfMsg d p).relabel f = lfMsg (d.relabel f) (p.relabel f) := by
  simp only [lfMsg, Term.relabel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_lfAgentId {α β : Type*} (f : α → β) (a : Ag) :
    (lfAgentId (AppFn := AppFn) (AppRel := AppRel) (n := n) a).relabel f = lfAgentId a := by
  simp only [lfAgentId, Term.relabel]; congr 1; funext i; exact Fin.elim0 i

theorem lfCons_inj {α : Type*} {h₁ t₁ h₂ t₂ : (LiftedLang Ag AppFn AppRel n).Term α}
    (hEq : lfCons h₁ t₁ = lfCons h₂ t₂) : h₁ = h₂ ∧ t₁ = t₂ := by
  have hfn : (![h₁, t₁] : Fin 2 → (LiftedLang Ag AppFn AppRel n).Term α) = ![h₂, t₂] := by
    injection hEq
  exact ⟨congrFun hfn 0, congrFun hfn 1⟩

theorem lfMsg_inj {α : Type*} {d₁ p₁ d₂ p₂ : (LiftedLang Ag AppFn AppRel n).Term α}
    (hEq : lfMsg d₁ p₁ = lfMsg d₂ p₂) : d₁ = d₂ ∧ p₁ = p₂ := by
  have hfn : (![d₁, p₁] : Fin 2 → (LiftedLang Ag AppFn AppRel n).Term α) = ![d₂, p₂] := by
    injection hEq
  exact ⟨congrFun hfn 0, congrFun hfn 1⟩

theorem lfAgentId_inj {α : Type*} {a b : Ag}
    (hEq : lfAgentId (AppFn := AppFn) (AppRel := AppRel) (n := n) (α := α) a = lfAgentId b) :
    a = b := by
  simp only [lfAgentId] at hEq
  cases hEq with
  | refl => rfl

end LiftOps

/-! ### The `network` Predicate and SRSW Cold-Call Clauses -/

section NetworkClauses

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w}
variable {n : ℕ} {P : Finset Ag}

/-- Even/odd slot decomposition of `Fin (2 * n)`: argument `2 * k` carries agent `k`'s outgoing
stream (`Out_k?`) and argument `2 * k + 1` carries agent `k`'s incoming stream (`In_k`). -/
@[expose] def networkArgs {α : Type*}
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) :
    Fin (2 * n) → (LiftedLang Ag AppFn AppRel n).Term α :=
  fun idx =>
    if idx.1 % 2 = 0 then outArg ⟨idx.1 / 2, by omega⟩
    else inArg ⟨idx.1 / 2, by omega⟩

theorem networkArgs_even {α : Type*}
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) (k : Fin n) :
    networkArgs outArg inArg ⟨2 * k.1, by omega⟩ = outArg k := by
  simp [networkArgs]

theorem networkArgs_odd {α : Type*}
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) (k : Fin n) :
    networkArgs outArg inArg ⟨2 * k.1 + 1, by omega⟩ = inArg k := by
  have h1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
  simp only [networkArgs, h1, ↓reduceIte]
  congr 1; exact Fin.ext (by dsimp; omega)

/-- Construct a `(2 * n)`-ary `network(out_0, in_0, ..., out_{n-1}, in_{n-1})` atom. -/
@[expose, simps] def networkAtom {α : Type*}
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) :
    Atom (LiftedLang Ag AppFn AppRel n) α :=
  ⟨2 * n, LiftedRel.network, networkArgs outArg inArg⟩

theorem networkArgs_apply {α : Type*}
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) (idx : Fin (2 * n)) :
    networkArgs outArg inArg idx =
      if idx.1 % 2 = 0 then outArg ⟨idx.1 / 2, by omega⟩
      else inArg ⟨idx.1 / 2, by omega⟩ := rfl

theorem networkAtom_inj {α : Type*}
    {out₁ in₁ out₂ in₂ : Fin n → (LiftedLang Ag AppFn AppRel n).Term α}
    (h : networkAtom out₁ in₁ = networkAtom out₂ in₂) :
    ∀ k : Fin n, out₁ k = out₂ k ∧ in₁ k = in₂ k := by
  have hfn : networkArgs out₁ in₁ = networkArgs out₂ in₂ :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  intro k
  constructor
  · simpa [networkArgs_even] using congrFun hfn ⟨2 * k.1, by omega⟩
  · simpa [networkArgs_odd] using congrFun hfn ⟨2 * k.1 + 1, by omega⟩

theorem relabel_networkAtom {α β : Type*} (f : α → β)
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) :
    (networkAtom outArg inArg).relabel f =
      networkAtom (fun k => (outArg k).relabel f) (fun k => (inArg k).relabel f) := by
  change Atom.mk (2 * n) (LiftedRel.network : (LiftedLang Ag AppFn AppRel n).Relations (2 * n))
    (fun idx => (networkArgs outArg inArg idx).relabel f) =
    Atom.mk (2 * n) (LiftedRel.network : (LiftedLang Ag AppFn AppRel n).Relations (2 * n))
      (networkArgs (fun k => (outArg k).relabel f) (fun k => (inArg k).relabel f))
  congr 1; funext idx; simp only [networkArgs]; split <;> rfl

theorem subst_networkAtom {α β : Type*} (σ : α → (LiftedLang Ag AppFn AppRel n).Term β)
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) :
    (networkAtom outArg inArg).subst σ =
      networkAtom (fun k => (outArg k).subst σ) (fun k => (inArg k).subst σ) := by
  change Atom.mk (2 * n) (LiftedRel.network : (LiftedLang Ag AppFn AppRel n).Relations (2 * n))
    (fun idx => (networkArgs outArg inArg idx).subst σ) =
    Atom.mk (2 * n) (LiftedRel.network : (LiftedLang Ag AppFn AppRel n).Relations (2 * n))
      (networkArgs (fun k => (outArg k).subst σ) (fun k => (inArg k).subst σ))
  congr 1; funext idx; simp only [networkArgs]; split <;> rfl

/-- Canonical template variable `Sum.inr (2 * k)` for `Out_k` in `network` clauses. -/
@[expose] def netOutTpl (k : Fin n) : LiftedVar Ag V := Sum.inr (2 * k.1)

/-- Canonical template variable `Sum.inr (2 * k + 1)` for `In_k` in `network` clauses. -/
@[expose] def netInTpl (k : Fin n) : LiftedVar Ag V := Sum.inr (2 * k.1 + 1)

/-- Canonical template variable `Sum.inr (2 * n)` for payload `X` in `network` clauses. -/
@[expose] def netPayTpl (n : ℕ) : LiftedVar Ag V := Sum.inr (2 * n)

theorem netOutTpl_eq_inr (k : Fin n) :
    netOutTpl (Ag := Ag) (V := V) k = Sum.inr (2 * k.1) := rfl

theorem netInTpl_eq_inr (k : Fin n) :
    netInTpl (Ag := Ag) (V := V) k = Sum.inr (2 * k.1 + 1) := rfl

theorem netPayTpl_eq_inr (n : ℕ) :
    netPayTpl (Ag := Ag) (V := V) n = Sum.inr (2 * n) := rfl

/-- Recursive body atom `network(Out_0?, In_0, ..., Out_{n-1}?, In_{n-1})` shared by all
`network` clauses. -/
@[expose] def networkBodyAtom :
    Atom (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) :=
  networkAtom
    (fun k => Term.var (.reader (netOutTpl k)))
    (fun k => Term.var (.writer (netInTpl k)))

theorem networkBodyAtom_eq_networkAtom :
    networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n) =
      networkAtom (fun k => Term.var (.reader (netOutTpl k)))
        (fun k => Term.var (.writer (netInTpl k))) := rfl

/-- SRSW `network` clause for Cold-call from `enum i` to `enum j` (`i ≠ j`) with a **bare-writer**
payload `W`: head has `[msg(q, X?) | Out_i]` at `2*i` and `[msg(q, X) | In_j?]` at `2*j+1`.
Placed BEFORE `coldcallValClause` so `first_clause` priority holds for all payloads. -/
@[expose, simps] def coldcallWriterClause (enum : Fin n ≃ P) (i j : Fin n) :
    Clause (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) :=
  let q := (enum j).1
  ⟨networkAtom
    (fun k =>
      if k = i then lfCons (lfMsg (lfAgentId q) (Term.var (.reader (netPayTpl n))))
        (Term.var (.writer (netOutTpl k)))
      else Term.var (.writer (netOutTpl k)))
    (fun k =>
      if k = j then lfCons (lfMsg (lfAgentId q) (Term.var (.writer (netPayTpl n))))
        (Term.var (.reader (netInTpl k)))
      else Term.var (.reader (netInTpl k))),
   [networkBodyAtom]⟩

/-- SRSW `network` clause for Cold-call from `enum i` to `enum j` (`i ≠ j`) with a **non-writer**
payload `T`: head has `[msg(q, X) | Out_i]` at `2*i` and `[msg(q, X?) | In_j?]` at `2*j+1`. -/
@[expose, simps] def coldcallValClause (enum : Fin n ≃ P) (i j : Fin n) :
    Clause (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) :=
  let q := (enum j).1
  ⟨networkAtom
    (fun k =>
      if k = i then lfCons (lfMsg (lfAgentId q) (Term.var (.writer (netPayTpl n))))
        (Term.var (.writer (netOutTpl k)))
      else Term.var (.writer (netOutTpl k)))
    (fun k =>
      if k = j then lfCons (lfMsg (lfAgentId q) (Term.var (.reader (netPayTpl n))))
        (Term.var (.reader (netInTpl k)))
      else Term.var (.reader (netInTpl k))),
   [networkBodyAtom]⟩

private theorem networkAtom_vars_nodup_helper {α : Type*}
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α)
    (hnd : ∀ idx : Fin (2 * n), (termVars (networkArgs outArg inArg idx)).Nodup)
    (hdisj : ∀ idx₁ idx₂ : Fin (2 * n), idx₁ ≠ idx₂ →
      ∀ v ∈ termVars (networkArgs outArg inArg idx₁),
      v ∉ termVars (networkArgs outArg inArg idx₂)) :
    (networkAtom outArg inArg).vars.Nodup := by
  change ((List.finRange (2 * n)).flatMap
    (fun idx => termVars (networkArgs outArg inArg idx))).Nodup
  rw [List.nodup_flatMap]
  refine ⟨fun idx _ => hnd idx, ?_⟩
  exact (List.nodup_finRange (2 * n)).pairwise_of_forall_ne (fun idx₁ _ idx₂ _ hne v hv₁ hv₂ =>
    hdisj idx₁ idx₂ hne v hv₁ hv₂)

theorem mem_networkAtom_vars_iff {α : Type*}
    (outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term α) (v : α) :
    v ∈ (networkAtom outArg inArg).vars ↔
      (∃ k : Fin n, v ∈ termVars (outArg k)) ∨ (∃ k : Fin n, v ∈ termVars (inArg k)) := by
  change v ∈ (List.finRange (2 * n)).flatMap
    (fun idx => termVars (networkArgs outArg inArg idx)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨idx, _, hv⟩
    by_cases he : idx.1 % 2 = 0
    · left; refine ⟨⟨idx.1 / 2, by omega⟩, ?_⟩
      simpa [networkArgs, he] using hv
    · right; refine ⟨⟨idx.1 / 2, by omega⟩, ?_⟩
      simpa [networkArgs, he] using hv
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨⟨2 * k.1, by omega⟩, List.mem_finRange _, ?_⟩
      rwa [networkArgs_even]
    · refine ⟨⟨2 * k.1 + 1, by omega⟩, List.mem_finRange _, ?_⟩
      rwa [networkArgs_odd]

/-- Every `coldcallWriterClause` satisfies the SRSW syntactic restriction. -/
theorem coldcallWriterClause_srsw (enum : Fin n ≃ P) (i j : Fin n) :
    (coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j).SatisfiesSRSW := by
  let c := coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j
  have hhead_mem : ∀ v : GLPVar (LiftedVar Ag V), v ∈ c.head.vars ↔
      v = .reader (netPayTpl n) ∨ v = .writer (netPayTpl n) ∨
      (∃ k : Fin n, v = .writer (netOutTpl k)) ∨ (∃ k : Fin n, v = .reader (netInTpl k)) := by
    intro v
    simp only [c, coldcallWriterClause]
    rw [mem_networkAtom_vars_iff]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl ⟨k, h2⟩))
        · simp only [hki, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          exact Or.inr (Or.inr (Or.inl ⟨k, hk⟩))
      · by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inr ⟨k, h2⟩))
        · simp only [hkj, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          exact Or.inr (Or.inr (Or.inr ⟨k, hk⟩))
    · rintro (rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
      · left
        exact ⟨i, by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩
      · right
        exact ⟨j, by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩
      · left; refine ⟨k, ?_⟩
        by_cases hki : k = i <;>
          simp [hki, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
      · right; refine ⟨k, ?_⟩
        by_cases hkj : k = j <;>
          simp [hkj, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
  have hbody_mem : ∀ v : GLPVar (LiftedVar Ag V),
      v ∈ (networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n)).vars ↔
      (∃ k : Fin n, v = .reader (netOutTpl k)) ∨ (∃ k : Fin n, v = .writer (netInTpl k)) := by
    intro v
    simp only [networkBodyAtom]
    rw [mem_networkAtom_vars_iff]
    simp [termVars_var]
  have hhead_nd : c.head.vars.Nodup := by
    apply networkAtom_vars_nodup_helper
    · intro idx
      by_cases he : idx.1 % 2 = 0
      · simp only [networkArgs, he, ↓reduceIte]
        by_cases hki : (⟨idx.1 / 2, by omega⟩ : Fin n) = i
        · simp only [hki, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true]
          intro h; cases h
        · simp [hki, termVars_var]
      · simp only [networkArgs, he, ↓reduceIte]
        by_cases hkj : (⟨idx.1 / 2, by omega⟩ : Fin n) = j
        · simp only [hkj, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true]
          intro h; cases h
        · simp [hkj, termVars_var]
    · intro idx₁ idx₂ hne v hv₁ hv₂
      have hspec : ∀ idx : Fin (2 * n), v ∈ termVars
          (networkArgs (AppFn := AppFn) (AppRel := AppRel)
            (fun k => if k = i then
              lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.reader (netPayTpl n))))
                (Term.var (.writer (netOutTpl k)))
              else Term.var (.writer (netOutTpl k)))
            (fun k => if k = j then
              lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.writer (netPayTpl n))))
                (Term.var (.reader (netInTpl k)))
              else Term.var (.reader (netInTpl k))) idx) →
          (idx.1 % 2 = 0 ∧ (v = .writer (Sum.inr (2 * (idx.1 / 2))) ∨
            (idx.1 / 2 = i.1 ∧ v = .reader (Sum.inr (2 * n))))) ∨
          (idx.1 % 2 ≠ 0 ∧ (v = .reader (Sum.inr (2 * (idx.1 / 2) + 1)) ∨
            (idx.1 / 2 = j.1 ∧ v = .writer (Sum.inr (2 * n))))) := by
        intro idx hv
        by_cases he : idx.1 % 2 = 0
        · left; refine ⟨he, ?_⟩
          simp only [networkArgs, he, ↓reduceIte] at hv
          by_cases hki : (⟨idx.1 / 2, by omega⟩ : Fin n) = i
          · simp only [hki, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
              termVars_var, List.nil_append, List.cons_append, List.mem_cons,
              List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact Or.inr ⟨congrArg Fin.val hki, rfl⟩
            · exact Or.inl (by simp [netOutTpl, ← congrArg Fin.val hki])
          · simp only [hki, ↓reduceIte, termVars_var, List.mem_singleton] at hv
            exact Or.inl hv
        · right; refine ⟨he, ?_⟩
          simp only [networkArgs, he, ↓reduceIte] at hv
          by_cases hkj : (⟨idx.1 / 2, by omega⟩ : Fin n) = j
          · simp only [hkj, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
              termVars_var, List.nil_append, List.cons_append, List.mem_cons,
              List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact Or.inr ⟨congrArg Fin.val hkj, rfl⟩
            · exact Or.inl (by simp [netInTpl, ← congrArg Fin.val hkj])
          · simp only [hkj, ↓reduceIte, termVars_var, List.mem_singleton] at hv
            exact Or.inl hv
      rcases hspec idx₁ hv₁ with ⟨he₁, h₁⟩ | ⟨ho₁, h₁⟩ <;>
        rcases hspec idx₂ hv₂ with ⟨he₂, h₂⟩ | ⟨ho₂, h₂⟩
      · rcases h₁ with rfl | ⟨hi₁, rfl⟩ <;> rcases h₂ with hEq | ⟨hi₂, hEq⟩
        · simp only [GLPVar.writer.injEq, Sum.inr.injEq] at hEq
          exact hne (Fin.ext (by omega))
        · cases hEq
        · cases hEq
        · exact hne (Fin.ext (by omega))
      · rcases h₁ with rfl | ⟨_, rfl⟩ <;> rcases h₂ with hEq | ⟨_, hEq⟩
        · cases hEq
        · simp only [GLPVar.writer.injEq, Sum.inr.injEq] at hEq; omega
        · simp only [GLPVar.reader.injEq, Sum.inr.injEq] at hEq; omega
        · cases hEq
      · rcases h₁ with rfl | ⟨_, rfl⟩ <;> rcases h₂ with hEq | ⟨_, hEq⟩
        · cases hEq
        · simp only [GLPVar.reader.injEq, Sum.inr.injEq] at hEq; omega
        · simp only [GLPVar.writer.injEq, Sum.inr.injEq] at hEq; omega
        · cases hEq
      · rcases h₁ with rfl | ⟨hj₁, rfl⟩ <;> rcases h₂ with hEq | ⟨hj₂, hEq⟩
        · simp only [GLPVar.reader.injEq, Sum.inr.injEq] at hEq
          exact hne (Fin.ext (by omega))
        · cases hEq
        · cases hEq
        · exact hne (Fin.ext (by omega))
  have hbody_nd :
      (networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel)
        (V := V) (n := n)).vars.Nodup := by
    apply networkAtom_vars_nodup_helper
    · intro idx; by_cases he : idx.1 % 2 = 0 <;> simp [networkArgs, he, termVars_var]
    · intro idx₁ idx₂ hne v hv₁ hv₂
      by_cases he₁ : idx₁.1 % 2 = 0 <;> by_cases he₂ : idx₂.1 % 2 = 0
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂
        simp only [GLPVar.reader.injEq, netOutTpl, Sum.inr.injEq] at hv₂
        exact hne (Fin.ext (by omega))
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂; cases hv₂
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂; cases hv₂
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂
        simp only [GLPVar.writer.injEq, netInTpl, Sum.inr.injEq] at hv₂
        exact hne (Fin.ext (by omega))
  rw [Clause.satisfiesSRSW_iff]
  refine ⟨?_, ?_⟩
  · rw [Clause.satisfiesSO_iff]
    change (c.head.vars ++ (networkBodyAtom.vars ++ [])).Nodup
    rw [List.append_nil, List.nodup_append]
    refine ⟨hhead_nd, hbody_nd, ?_⟩
    intro v hv₁ w hv₂ hEq
    subst hEq
    rw [hhead_mem] at hv₁
    rw [hbody_mem] at hv₂
    rcases hv₁ with rfl | rfl | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hv₂ with ⟨k₂, h⟩ | ⟨k₂, h⟩
    · simp only [GLPVar.reader.injEq, netPayTpl, netOutTpl, Sum.inr.injEq] at h; omega
    · cases h
    · cases h
    · simp only [GLPVar.writer.injEq, netPayTpl, netInTpl, Sum.inr.injEq] at h; omega
    · cases h
    · simp only [GLPVar.writer.injEq, netOutTpl, netInTpl, Sum.inr.injEq] at h; omega
    · simp only [GLPVar.reader.injEq, netInTpl, netOutTpl, Sum.inr.injEq] at h; omega
    · cases h
  · intro v
    let nb := networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n)
    have hiff : ∀ x, GLPVar.writer x ∈ c.head.vars ++ (nb.vars ++ []) ↔
        GLPVar.reader x ∈ c.head.vars ++ (nb.vars ++ []) := by
      intro x
      rw [List.append_nil, List.mem_append, List.mem_append, hhead_mem, hbody_mem,
        hhead_mem, hbody_mem]
      constructor
      · rintro ((h | h | ⟨k, h⟩ | ⟨k, h⟩) | (⟨k, h⟩ | ⟨k, h⟩))
        · cases h
        · cases h; exact Or.inl (Or.inl rfl)
        · cases h; exact Or.inr (Or.inl ⟨k, rfl⟩)
        · cases h
        · cases h
        · cases h; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))
      · rintro ((h | h | ⟨k, h⟩ | ⟨k, h⟩) | (⟨k, h⟩ | ⟨k, h⟩))
        · cases h; exact Or.inl (Or.inr (Or.inl rfl))
        · cases h
        · cases h
        · cases h; exact Or.inr (Or.inr ⟨k, rfl⟩)
        · cases h; exact Or.inl (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
        · cases h
    cases v with
    | writer x => exact hiff x
    | reader x => exact (hiff x).symm

/-- Every `coldcallValClause` satisfies the SRSW syntactic restriction. -/
theorem coldcallValClause_srsw (enum : Fin n ≃ P) (i j : Fin n) :
    (coldcallValClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j).SatisfiesSRSW := by
  let c := coldcallValClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j
  have hhead_mem : ∀ v : GLPVar (LiftedVar Ag V), v ∈ c.head.vars ↔
      v = .writer (netPayTpl n) ∨ v = .reader (netPayTpl n) ∨
      (∃ k : Fin n, v = .writer (netOutTpl k)) ∨ (∃ k : Fin n, v = .reader (netInTpl k)) := by
    intro v
    simp only [c, coldcallValClause]
    rw [mem_networkAtom_vars_iff]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl ⟨k, h2⟩))
        · simp only [hki, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          exact Or.inr (Or.inr (Or.inl ⟨k, hk⟩))
      · by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hk
          rcases hk with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inr ⟨k, h2⟩))
        · simp only [hkj, ↓reduceIte, termVars_var, List.mem_singleton] at hk
          exact Or.inr (Or.inr (Or.inr ⟨k, hk⟩))
    · rintro (rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
      · left
        exact ⟨i, by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩
      · right
        exact ⟨j, by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩
      · left; refine ⟨k, ?_⟩
        by_cases hki : k = i <;>
          simp [hki, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
      · right; refine ⟨k, ?_⟩
        by_cases hkj : k = j <;>
          simp [hkj, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]
  have hbody_mem : ∀ v : GLPVar (LiftedVar Ag V),
      v ∈ (networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n)).vars ↔
      (∃ k : Fin n, v = .reader (netOutTpl k)) ∨ (∃ k : Fin n, v = .writer (netInTpl k)) := by
    intro v
    simp only [networkBodyAtom]
    rw [mem_networkAtom_vars_iff]
    simp [termVars_var]
  have hhead_nd : c.head.vars.Nodup := by
    apply networkAtom_vars_nodup_helper
    · intro idx
      by_cases he : idx.1 % 2 = 0
      · simp only [networkArgs, he, ↓reduceIte]
        by_cases hki : (⟨idx.1 / 2, by omega⟩ : Fin n) = i
        · simp only [hki, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true]
          intro h
          simp only [GLPVar.writer.injEq, netPayTpl, netOutTpl, Sum.inr.injEq] at h
          omega
        · simp [hki, termVars_var]
      · simp only [networkArgs, he, ↓reduceIte]
        by_cases hkj : (⟨idx.1 / 2, by omega⟩ : Fin n) = j
        · simp only [hkj, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
            termVars_var, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true]
          intro h
          simp only [GLPVar.reader.injEq, netPayTpl, netInTpl, Sum.inr.injEq] at h
          omega
        · simp [hkj, termVars_var]
    · intro idx₁ idx₂ hne v hv₁ hv₂
      have hspec : ∀ idx : Fin (2 * n), v ∈ termVars
          (networkArgs (AppFn := AppFn) (AppRel := AppRel)
            (fun k => if k = i then
              lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.writer (netPayTpl n))))
                (Term.var (.writer (netOutTpl k)))
              else Term.var (.writer (netOutTpl k)))
            (fun k => if k = j then
              lfCons (lfMsg (lfAgentId (enum j).1) (Term.var (.reader (netPayTpl n))))
                (Term.var (.reader (netInTpl k)))
              else Term.var (.reader (netInTpl k))) idx) →
          (idx.1 % 2 = 0 ∧ (v = .writer (Sum.inr (2 * (idx.1 / 2))) ∨
            (idx.1 / 2 = i.1 ∧ v = .writer (Sum.inr (2 * n))))) ∨
          (idx.1 % 2 ≠ 0 ∧ (v = .reader (Sum.inr (2 * (idx.1 / 2) + 1)) ∨
            (idx.1 / 2 = j.1 ∧ v = .reader (Sum.inr (2 * n))))) := by
        intro idx hv
        by_cases he : idx.1 % 2 = 0
        · left; refine ⟨he, ?_⟩
          simp only [networkArgs, he, ↓reduceIte] at hv
          by_cases hki : (⟨idx.1 / 2, by omega⟩ : Fin n) = i
          · simp only [hki, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
              termVars_var, List.nil_append, List.cons_append, List.mem_cons,
              List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact Or.inr ⟨congrArg Fin.val hki, rfl⟩
            · exact Or.inl (by simp [netOutTpl, ← congrArg Fin.val hki])
          · simp only [hki, ↓reduceIte, termVars_var, List.mem_singleton] at hv
            exact Or.inl hv
        · right; refine ⟨he, ?_⟩
          simp only [networkArgs, he, ↓reduceIte] at hv
          by_cases hkj : (⟨idx.1 / 2, by omega⟩ : Fin n) = j
          · simp only [hkj, ↓reduceIte, termVars_lfCons, termVars_lfMsg, termVars_lfAgentId,
              termVars_var, List.nil_append, List.cons_append, List.mem_cons,
              List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact Or.inr ⟨congrArg Fin.val hkj, rfl⟩
            · exact Or.inl (by simp [netInTpl, ← congrArg Fin.val hkj])
          · simp only [hkj, ↓reduceIte, termVars_var, List.mem_singleton] at hv
            exact Or.inl hv
      rcases hspec idx₁ hv₁ with ⟨he₁, h₁⟩ | ⟨ho₁, h₁⟩ <;>
        rcases hspec idx₂ hv₂ with ⟨he₂, h₂⟩ | ⟨ho₂, h₂⟩
      · rcases h₁ with rfl | ⟨hi₁, rfl⟩ <;> rcases h₂ with hEq | ⟨hi₂, hEq⟩
        · simp only [GLPVar.writer.injEq, Sum.inr.injEq] at hEq; exact hne (Fin.ext (by omega))
        · simp only [GLPVar.writer.injEq, Sum.inr.injEq] at hEq; omega
        · simp only [GLPVar.writer.injEq, Sum.inr.injEq] at hEq; omega
        · exact hne (Fin.ext (by omega))
      · rcases h₁ with rfl | ⟨_, rfl⟩ <;> rcases h₂ with hEq | ⟨_, hEq⟩ <;> cases hEq
      · rcases h₁ with rfl | ⟨_, rfl⟩ <;> rcases h₂ with hEq | ⟨_, hEq⟩ <;> cases hEq
      · rcases h₁ with rfl | ⟨hj₁, rfl⟩ <;> rcases h₂ with hEq | ⟨hj₂, hEq⟩
        · simp only [GLPVar.reader.injEq, Sum.inr.injEq] at hEq; exact hne (Fin.ext (by omega))
        · simp only [GLPVar.reader.injEq, Sum.inr.injEq] at hEq; omega
        · simp only [GLPVar.reader.injEq, Sum.inr.injEq] at hEq; omega
        · exact hne (Fin.ext (by omega))
  have hbody_nd :
      (networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel)
        (V := V) (n := n)).vars.Nodup := by
    apply networkAtom_vars_nodup_helper
    · intro idx; by_cases he : idx.1 % 2 = 0 <;> simp [networkArgs, he, termVars_var]
    · intro idx₁ idx₂ hne v hv₁ hv₂
      by_cases he₁ : idx₁.1 % 2 = 0 <;> by_cases he₂ : idx₂.1 % 2 = 0
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂
        simp only [GLPVar.reader.injEq, netOutTpl, Sum.inr.injEq] at hv₂
        exact hne (Fin.ext (by omega))
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂; cases hv₂
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂; cases hv₂
      · simp only [networkArgs, he₁, he₂, ↓reduceIte, termVars_var, List.mem_singleton] at hv₁ hv₂
        rw [hv₁] at hv₂
        simp only [GLPVar.writer.injEq, netInTpl, Sum.inr.injEq] at hv₂
        exact hne (Fin.ext (by omega))
  rw [Clause.satisfiesSRSW_iff]
  refine ⟨?_, ?_⟩
  · rw [Clause.satisfiesSO_iff]
    change (c.head.vars ++ (networkBodyAtom.vars ++ [])).Nodup
    rw [List.append_nil, List.nodup_append]
    refine ⟨hhead_nd, hbody_nd, ?_⟩
    intro v hv₁ w hv₂ hEq
    subst hEq
    rw [hhead_mem] at hv₁
    rw [hbody_mem] at hv₂
    rcases hv₁ with rfl | rfl | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hv₂ with ⟨k₂, h⟩ | ⟨k₂, h⟩
    · cases h
    · simp only [GLPVar.writer.injEq, netPayTpl, netInTpl, Sum.inr.injEq] at h; omega
    · simp only [GLPVar.reader.injEq, netPayTpl, netOutTpl, Sum.inr.injEq] at h; omega
    · cases h
    · cases h
    · simp only [GLPVar.writer.injEq, netOutTpl, netInTpl, Sum.inr.injEq] at h; omega
    · simp only [GLPVar.reader.injEq, netInTpl, netOutTpl, Sum.inr.injEq] at h; omega
    · cases h
  · intro v
    let nb := networkBodyAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (n := n)
    have hiff : ∀ x, GLPVar.writer x ∈ c.head.vars ++ (nb.vars ++ []) ↔
        GLPVar.reader x ∈ c.head.vars ++ (nb.vars ++ []) := by
      intro x
      rw [List.append_nil, List.mem_append, List.mem_append, hhead_mem, hbody_mem,
        hhead_mem, hbody_mem]
      constructor
      · rintro ((h | h | ⟨k, h⟩ | ⟨k, h⟩) | (⟨k, h⟩ | ⟨k, h⟩))
        · cases h; exact Or.inl (Or.inr (Or.inl rfl))
        · cases h
        · cases h; exact Or.inr (Or.inl ⟨k, rfl⟩)
        · cases h
        · cases h
        · cases h; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))
      · rintro ((h | h | ⟨k, h⟩ | ⟨k, h⟩) | (⟨k, h⟩ | ⟨k, h⟩))
        · cases h
        · cases h; exact Or.inl (Or.inl rfl)
        · cases h
        · cases h; exact Or.inr (Or.inr ⟨k, rfl⟩)
        · cases h; exact Or.inl (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
        · cases h
    cases v with
    | writer x => exact hiff x
    | reader x => exact (hiff x).symm

/-- All distinct ordered pairs `(i, j)` (`i ≠ j`) in `Fin n × Fin n`. -/
@[expose] def distinctPairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))).filter
    (fun p => decide (p.1 ≠ p.2))

theorem mem_distinctPairs {i j : Fin n} (hne : i ≠ j) :
    (i, j) ∈ distinctPairs n := by
  simp only [distinctPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨⟨i, j, rfl⟩, hne⟩

theorem distinctPairs_nodup (n : ℕ) : (distinctPairs n).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange n).map (fun a b h => (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_finRange n).pairwise_of_forall_ne (fun i₁ _ i₂ _ hne p hp₁ hp₂ => by
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm)

/-- The GLP clauses defining `network` for `P` enumerated by `enum : Fin n ≃ P`: for each ordered
pair `(i, j)` with `i ≠ j`, includes `coldcallWriterClause enum i j` followed by
`coldcallValClause enum i j`. -/
@[expose] def networkClauses (enum : Fin n ≃ P) :
    List (Clause (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V))) :=
  (distinctPairs n).flatMap (fun p =>
    [coldcallWriterClause enum p.1 p.2, coldcallValClause enum p.1 p.2])

/-- The lifted GLP program `M'` augmenting `M` with the SRSW `network` clauses (`main.tex:487`). -/
@[expose, simps] def liftedProgram
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (enum : Fin n ≃ P) :
    GLPProgram (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) where
  clauses := M.clauses.map liftClause ++ networkClauses enum
  srsw := by
    intro c hc
    rcases List.mem_append.mp hc with hM | hnet
    · rw [List.mem_map] at hM
      rcases hM with ⟨c₀, hc₀, rfl⟩
      exact liftClause_srsw (M.srsw c₀ hc₀)
    · rw [networkClauses, List.mem_flatMap] at hnet
      rcases hnet with ⟨⟨i, j⟩, _, hpair⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · exact coldcallWriterClause_srsw enum i j
      · exact coldcallValClause_srsw enum i j

/-- No clause from `M.clauses.map liftClause` can unify with a `network` atom. -/
theorem not_canReduceWith_network_of_lift [DecidableEq Ag] [DecidableEq V]
    {outArg inArg : Fin n → (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))}
    {c₀ : Clause (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))} :
    ¬ CanReduceWith (networkAtom outArg inArg) (liftClause (n := n) c₀) := by
  rw [canReduceWith_iff]
  rintro ⟨_, σ, hred⟩
  rcases (glpReduction_iff ..).mp hred with ⟨ρ, _, _, hmgu⟩
  have hu := hmgu.unifies
  cases c₀ with
  | mk hd bd =>
    cases hd with
    | mk k r args =>
      simp only [networkAtom, liftClause_head, liftAtom, liftAtomMap_mk,
        Clause.relabel_head] at hu
      injection hu with hk hrel
      subst hk
      cases hrel

/-- A `network` atom whose `2*i` argument is `[msg(enum j, payload) | nextOut?]` and whose other
`2*k` arguments (`k ≠ i`) are bare readers `netOut_k?` cannot reduce with any
`coldcallWriterClause enum i' j'` or `coldcallValClause enum i' j'` having `(i', j') ≠ (i, j)`. -/
theorem not_canReduceWith_network_ne_pair [DecidableEq Ag] [DecidableEq V]
    (enum : Fin n ≃ P) {i j i' j' : Fin n} (hne : i' ≠ i ∨ j' ≠ j)
    {outVar : Fin n → LiftedVar Ag V} {inVar : Fin n → LiftedVar Ag V}
    {payload : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))}
    {nextOut : LiftedVar Ag V} :
    let goal := networkAtom
      (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) payload)
        (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
      (fun k => Term.var (.writer (inVar k)))
    ¬ CanReduceWith goal (coldcallWriterClause enum i' j') ∧
    ¬ CanReduceWith goal (coldcallValClause enum i' j') := by
  intro goal
  have aux : ∀ (isW : Bool),
      let c := if isW then coldcallWriterClause enum i' j' else coldcallValClause enum i' j'
      ¬ CanReduceWith goal c := by
    intro isW c
    rw [canReduceWith_iff]
    rintro ⟨_, σ, hred⟩
    rcases (glpReduction_iff ..).mp hred with ⟨ρ, _, _, hmgu⟩
    have hu := hmgu.unifies
    cases isW
    · simp only [c, goal, Bool.false_eq_true, ↓reduceIte, coldcallValClause_head,
        Clause.relabel_head, relabel_networkAtom, subst_networkAtom] at hu
      have harg := fun k => (networkAtom_inj hu k).1
      by_cases hi : i' = i
      · subst hi
        have hj : j' ≠ j := hne.resolve_left (fun h => h rfl)
        have h2i := harg i'
        simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId,
          subst_lfCons, subst_lfMsg, subst_lfAgentId] at h2i
        exact hj (enum.injective
          (Subtype.ext (lfAgentId_inj (lfMsg_inj (lfCons_inj h2i).1).1).symm))
      · have h2i' := harg i'
        simp only [hi, ↓reduceIte, relabel_lfCons, subst_lfCons, Term.subst,
          WriterSubst.toFun_reader] at h2i'
        cases h2i'
    · simp only [c, goal, ↓reduceIte, coldcallWriterClause_head, Clause.relabel_head,
        relabel_networkAtom, subst_networkAtom] at hu
      have harg := fun k => (networkAtom_inj hu k).1
      by_cases hi : i' = i
      · subst hi
        have hj : j' ≠ j := hne.resolve_left (fun h => h rfl)
        have h2i := harg i'
        simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId,
          subst_lfCons, subst_lfMsg, subst_lfAgentId] at h2i
        exact hj (enum.injective
          (Subtype.ext (lfAgentId_inj (lfMsg_inj (lfCons_inj h2i).1).1).symm))
      · have h2i' := harg i'
        simp only [hi, ↓reduceIte, relabel_lfCons, subst_lfCons, Term.subst,
          WriterSubst.toFun_reader] at h2i'
        cases h2i'
  exact ⟨aux true, aux false⟩

/-- When `isWriterTerm payload = false`, `coldcallWriterClause enum i j` cannot reduce the
`network` goal (ensuring `coldcallValClause enum i j` satisfies `first_clause` priority!). -/
theorem not_canReduceWith_writerClause_of_nonWriter [DecidableEq Ag] [DecidableEq V]
    (enum : Fin n ≃ P) (i j : Fin n)
    {outVar inVar : Fin n → LiftedVar Ag V}
    {payload : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))}
    (hnot : isWriterTerm payload = false) {nextOut : LiftedVar Ag V} :
    let goal := networkAtom
      (fun k => if k = i then lfCons (lfMsg (lfAgentId (enum j).1) payload)
        (Term.var (.reader nextOut)) else Term.var (.reader (outVar k)))
      (fun k => Term.var (.writer (inVar k)))
    ¬ CanReduceWith goal (coldcallWriterClause enum i j) := by
  intro goal
  rw [canReduceWith_iff]
  rintro ⟨_, σ, hred⟩
  rcases (glpReduction_iff ..).mp hred with ⟨ρ, hapart, _, hmgu⟩
  have hu := hmgu.unifies
  simp only [goal, coldcallWriterClause_head, Clause.relabel_head, relabel_networkAtom,
    subst_networkAtom] at hu
  have h2i := (networkAtom_inj hu i).1
  simp only [↓reduceIte, relabel_lfCons, relabel_lfMsg, relabel_lfAgentId,
    subst_lfCons, subst_lfMsg, subst_lfAgentId, Term.relabel, Term.subst] at h2i
  have hpay := (lfMsg_inj (lfCons_inj h2i).1).2
  have hrho : ρ.apply (.reader (netPayTpl n)) = .reader (ρ.onBase (netPayTpl n)) :=
    ρ.apply_reader (netPayTpl n)
  rw [hrho, WriterSubst.toFun_reader] at hpay
  cases payload with
  | func g ts =>
    simp only [Term.subst] at hpay
    cases hpay
  | var v =>
    cases v with
    | writer _ => simp at hnot
    | reader r =>
      simp only [Term.subst, WriterSubst.toFun_reader, Term.var.injEq, GLPVar.reader.injEq] at hpay
      have hr_goal : GLPVar.reader r ∈ goal.vars := by
        rw [mem_networkAtom_vars_iff]
        left; exact ⟨i, by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩
      have hp_clause : GLPVar.reader (ρ.onBase (netPayTpl n)) ∈
          ((coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum i j).relabel
            ρ.apply).vars := by
        rw [Clause.vars_relabel, List.mem_map]
        refine ⟨.reader (netPayTpl n), List.mem_append_left _ ?_, hrho⟩
        simp only [coldcallWriterClause]
        rw [mem_networkAtom_vars_iff]
        left; exact ⟨i, by simp [termVars_lfCons, termVars_lfMsg, termVars_lfAgentId, termVars_var]⟩
      exact (varsApart_iff _ _).mp hapart _ hp_clause _ hr_goal hpay.symm

/-- Locate the exact index of `coldcallWriterClause enum i j` and `coldcallValClause enum i j`
inside `liftedProgram M enum`, together with the `first_clause` characterization of all earlier
clauses. -/
theorem networkClause_getElem?_and_first
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (enum : Fin n ≃ P) {i j : Fin n} (hne : i ≠ j) :
    ∃ (idxW : ℕ),
      (liftedProgram M enum).clauses[idxW]? = some (coldcallWriterClause enum i j) ∧
      (liftedProgram M enum).clauses[idxW + 1]? = some (coldcallValClause enum i j) ∧
      ∀ (k : ℕ) (_hk : k < idxW)
        (c' : Clause (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V))),
        (liftedProgram M enum).clauses[k]? = some c' →
        (∃ c₀, c' = liftClause c₀) ∨
        (∃ i' j', (i' ≠ i ∨ j' ≠ j) ∧
          (c' = coldcallWriterClause enum i' j' ∨ c' = coldcallValClause enum i' j')) := by
  have hmem := mem_distinctPairs hne
  obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.mp hmem
  have hnd := distinctPairs_nodup n
  let idxW := M.clauses.length + 2 * pos
  have hflat_get : ∀ (l : List (Fin n × Fin n)) (m : ℕ) (hm : m < l.length),
      (l.flatMap (fun p =>
        [coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum p.1 p.2,
         coldcallValClause enum p.1 p.2]))[2 * m]? =
        some (coldcallWriterClause enum (l[m]'hm).1 (l[m]'hm).2) ∧
      (l.flatMap (fun p =>
        [coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum p.1 p.2,
         coldcallValClause enum p.1 p.2]))[2 * m + 1]? =
        some (coldcallValClause enum (l[m]'hm).1 (l[m]'hm).2) := by
    intro l
    induction l with
    | nil => intro m hm; exact False.elim (Nat.not_lt_zero _ hm)
    | cons hd tl ih =>
      intro m hm
      cases m with
      | zero => simp [List.flatMap_cons]
      | succ m' =>
        have hm' : m' < tl.length := Nat.lt_of_succ_lt_succ hm
        have h1 : 2 * (m' + 1) = 2 * m' + 2 := by omega
        have h2 : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
        simpa [List.flatMap_cons, h1, h2] using ih m' hm'
  have hflat_before : ∀ (l : List (Fin n × Fin n)) (k : ℕ)
      (c' : Clause (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V))),
      (l.flatMap (fun p =>
        [coldcallWriterClause (AppFn := AppFn) (AppRel := AppRel) (V := V) enum p.1 p.2,
         coldcallValClause enum p.1 p.2]))[k]? = some c' →
      ∃ (m : ℕ) (hm : m < l.length), k / 2 = m ∧
        (c' = coldcallWriterClause enum (l[m]'hm).1 (l[m]'hm).2 ∨
         c' = coldcallValClause enum (l[m]'hm).1 (l[m]'hm).2) := by
    intro l
    induction l with
    | nil => intro k c' h; simp at h
    | cons hd tl ih =>
      intro k c' h
      simp only [List.flatMap_cons, List.cons_append, List.nil_append] at h
      match k with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨0, Nat.zero_lt_succ _, rfl, Or.inl h.symm⟩
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨0, Nat.zero_lt_succ _, rfl, Or.inr h.symm⟩
      | k' + 2 =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨m, hm, hdiv, hdisj⟩ := ih k' c' h
        refine ⟨m + 1, Nat.succ_lt_succ hm, by omega, hdisj⟩
  refine ⟨idxW, ?_, ?_, ?_⟩
  · have hge : (M.clauses.map (liftClause (n := n))).length ≤ idxW := by
      rw [List.length_map]; exact Nat.le_add_right _ _
    rw [liftedProgram, List.getElem?_append_right hge, List.length_map]
    simp only [idxW, Nat.add_sub_cancel_left]
    have h := (hflat_get (distinctPairs n) pos hpos_lt).1
    rw [hpos_eq] at h; exact h
  · have hge : (M.clauses.map (liftClause (n := n))).length ≤ idxW + 1 := by
      rw [List.length_map]; omega
    rw [liftedProgram, List.getElem?_append_right hge, List.length_map]
    have hsub : idxW + 1 - M.clauses.length = 2 * pos + 1 := by omega
    rw [hsub]
    have h := (hflat_get (distinctPairs n) pos hpos_lt).2
    rw [hpos_eq] at h; exact h
  · intro k hk c' hc'
    by_cases hlt : k < M.clauses.length
    · left
      rw [liftedProgram, List.getElem?_append_left (by simp [hlt]), List.getElem?_map] at hc'
      cases hMk : M.clauses[k]? with
      | none => rw [hMk] at hc'; cases hc'
      | some c₀ =>
        rw [hMk, Option.map_some, Option.some.injEq] at hc'
        exact ⟨c₀, hc'.symm⟩
    · right
      have hge : (M.clauses.map (liftClause (n := n))).length ≤ k := by rw [List.length_map]; omega
      rw [liftedProgram, List.getElem?_append_right hge, List.length_map] at hc'
      obtain ⟨m, hm, hdiv, hdisj⟩ := hflat_before (distinctPairs n) (k - M.clauses.length) c' hc'
      have hm_lt : m < pos := by omega
      have hpair_ne : (distinctPairs n)[m]'hm ≠ (i, j) := by
        intro hEq
        rw [← hpos_eq] at hEq
        have := (List.Nodup.getElem_inj_iff hnd).mp hEq
        omega
      refine ⟨((distinctPairs n)[m]'hm).1, ((distinctPairs n)[m]'hm).2, ?_, hdisj⟩
      by_contra hnot
      push Not at hnot
      exact hpair_ne (Prod.ext hnot.1 hnot.2)

/-- Polarity-preserving lift from `AgentVar Ag V` to `LiftedVar Ag V`: maps readers via `Sum.inl`
and writers via an injection `fw` that is either `Sum.inl x` or a fresh `network` variable
`Sum.inr k` (created when a bare writer is transmitted via Cold-call). -/
structure WriterLift (Ag : Type u) (V : Type w) : Type (max u w) where
  /-- Image of writer base variables. -/
  fw : AgentVar Ag V → LiftedVar Ag V
  /-- `fw` is injective. -/
  fw_inj : Function.Injective fw
  /-- Every writer maps either to `Sum.inl x` (identity) or to a fresh `Sum.inr k`. -/
  fw_shape : ∀ x, fw x = Sum.inl x ∨ ∃ k, fw x = Sum.inr k

namespace WriterLift

variable {Ag : Type u} {V : Type w}

/-- The identity lift `Sum.inl` on both writers and readers. -/
@[expose] def id : WriterLift Ag V where
  fw := Sum.inl
  fw_inj := Sum.inl_injective
  fw_shape := fun _ => Or.inl rfl

/-- Action of a `WriterLift` on `GLPVar (AgentVar Ag V)`. -/
@[expose] def apply (wl : WriterLift Ag V) :
    GLPVar (AgentVar Ag V) → GLPVar (LiftedVar Ag V)
  | .writer x => .writer (wl.fw x)
  | .reader x => .reader (Sum.inl x)

@[simp] theorem apply_writer (wl : WriterLift Ag V) (x : AgentVar Ag V) :
    wl.apply (.writer x) = .writer (wl.fw x) := rfl

@[simp] theorem apply_reader (wl : WriterLift Ag V) (x : AgentVar Ag V) :
    wl.apply (.reader x) = .reader (Sum.inl x) := rfl

theorem apply_injective (wl : WriterLift Ag V) : Function.Injective wl.apply := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂
  · simp only [apply, GLPVar.writer.injEq] at h
    exact congrArg GLPVar.writer (wl.fw_inj h)
  · cases h
  · cases h
  · simp only [apply, GLPVar.reader.injEq] at h
    exact congrArg GLPVar.reader (Sum.inl_injective h)

/-- Update a `WriterLift` at writer `w` to point to a fresh `Sum.inr k` not in `range wl.fw`. -/
@[expose] def update [DecidableEq Ag] [DecidableEq V] (wl : WriterLift Ag V)
    (w : AgentVar Ag V) (k : ℕ) (hfresh : ∀ y, wl.fw y ≠ Sum.inr k) : WriterLift Ag V where
  fw := fun x => if x = w then Sum.inr k else wl.fw x
  fw_inj := by
    intro x₁ x₂ h
    by_cases h₁ : x₁ = w <;> by_cases h₂ : x₂ = w
    · exact h₁.trans h₂.symm
    · simp only [h₁, h₂, ↓reduceIte] at h
      exact False.elim (hfresh x₂ h.symm)
    · simp only [h₁, h₂, ↓reduceIte] at h
      exact False.elim (hfresh x₁ h)
    · simp only [h₁, h₂, ↓reduceIte] at h
      exact wl.fw_inj h
  fw_shape := by
    intro x
    by_cases hx : x = w
    · subst hx; exact Or.inr ⟨k, by simp⟩
    · simp only [hx, ↓reduceIte]; exact wl.fw_shape x

theorem fw_update [DecidableEq Ag] [DecidableEq V] (wl : WriterLift Ag V)
    (w : AgentVar Ag V) (k : ℕ) (hfresh : ∀ y, wl.fw y ≠ Sum.inr k) (x : AgentVar Ag V) :
    (wl.update w k hfresh).fw x = if x = w then Sum.inr k else wl.fw x := rfl

@[simp] theorem fw_update_self [DecidableEq Ag] [DecidableEq V] (wl : WriterLift Ag V)
    (w : AgentVar Ag V) (k : ℕ) (hfresh : ∀ y, wl.fw y ≠ Sum.inr k) :
    (wl.update w k hfresh).fw w = Sum.inr k := by
  simp [update]

theorem fw_update_of_ne [DecidableEq Ag] [DecidableEq V] (wl : WriterLift Ag V)
    {w x : AgentVar Ag V} (hx : x ≠ w) (k : ℕ) (hfresh : ∀ y, wl.fw y ≠ Sum.inr k) :
    (wl.update w k hfresh).fw x = wl.fw x := by
  simp [update, hx]

theorem liftTermMap_apply_isWriter {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {n : ℕ}
    (wl : WriterLift Ag V) (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))) :
    isWriterTerm (liftTermMap (n := n) wl.apply t) = isWriterTerm t := by
  cases t with
  | var v => cases v <;> rfl
  | func _ _ => rfl

end WriterLift

/-- Helper: flattening pointwise-concatenated lists permutes to the concatenation of the two
`flatMap`s. -/
theorem perm_flatMap_append_pair {α β : Type*} (l : List α) (f g : α → List β) :
    (l.flatMap (fun a => f a ++ g a)).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    have h1 : (f a ++ g a ++ tl.flatMap (fun x => f x ++ g x)).Perm
        (f a ++ g a ++ (tl.flatMap f ++ tl.flatMap g)) := List.Perm.append_left _ ih
    have h2 : (f a ++ g a ++ (tl.flatMap f ++ tl.flatMap g)).Perm
        ((f a ++ tl.flatMap f) ++ (g a ++ tl.flatMap g)) := by
      simp only [List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm_assoc _ _ _
    exact h1.trans h2

/-- Helper: flattening over `Fin (2 * n)` permutes to flattening over even indices followed by
odd indices. -/
theorem perm_fin2n_split {α : Type*} {n : ℕ} (f : Fin (2 * n) → List α) :
    ((List.finRange (2 * n)).flatMap f).Perm
      ((List.finRange n).flatMap (fun k => f ⟨2 * k.1, by omega⟩) ++
       (List.finRange n).flatMap (fun k => f ⟨2 * k.1 + 1, by omega⟩)) := by
  have hfin_perm : (List.finRange (2 * n)).Perm
      ((List.finRange n).map (fun k => (⟨2 * k.1, by omega⟩ : Fin (2 * n))) ++
       (List.finRange n).map (fun k => (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)))) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange (2 * n)) ?_).mpr
    · intro idx
      simp only [List.mem_finRange, List.mem_append, List.mem_map, true_and, true_iff]
      by_cases he : idx.1 % 2 = 0
      · left; refine ⟨⟨idx.1 / 2, by omega⟩, Fin.ext ?_⟩; dsimp; omega
      · right; refine ⟨⟨idx.1 / 2, by omega⟩, Fin.ext ?_⟩; dsimp; omega
    · rw [List.nodup_append]
      refine ⟨(List.nodup_finRange n).map (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)),
        (List.nodup_finRange n).map (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)), ?_⟩
      intro a ha b hb hEq
      subst hEq
      rw [List.mem_map] at ha hb
      rcases ha with ⟨ka, _, rfl⟩
      rcases hb with ⟨kb, _, h⟩
      have := congrArg Fin.val h; dsimp at this; omega
  have hperm_fm : ∀ {l₁ l₂ : List (Fin (2 * n))}, l₁.Perm l₂ →
      (l₁.flatMap f).Perm (l₂.flatMap f) := by
    intro l₁ l₂ hp
    induction hp with
    | nil => exact List.Perm.nil
    | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simpa only [List.flatMap_append, List.flatMap_map, Function.comp_def] using hperm_fm hfin_perm

/-- Helper: flattening an indicator `if k = i then xs else []` over `List.finRange n` equals
`xs`. -/
theorem flatMap_finRange_ite {α : Type*} {n : ℕ} (i : Fin n) (xs : List α) :
    (List.finRange n).flatMap (fun k => if k = i then xs else []) = xs := by
  have hmem_i : i ∈ List.finRange n := List.mem_finRange i
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem_i
  have hnd_fr := List.nodup_finRange n
  rw [hsplit] at hnd_fr ⊢
  have hnot₁ : i ∉ l₁ := fun hm =>
    (List.nodup_append.mp hnd_fr).2.2 i hm i (List.mem_cons_self ..) rfl
  have hnot₂ : i ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd_fr).2.1).1
  have hnil : ∀ l : List (Fin n), i ∉ l → l.flatMap (fun k => if k = i then xs else []) = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a tl iht =>
      rw [List.mem_cons, not_or] at hl
      simp [Ne.symm hl.1, iht hl.2]
  simp [List.flatMap_append, List.flatMap_cons, hnil l₁ hnot₁, hnil l₂ hnot₂]

end NetworkClauses

end Papers.arxiv_2607_21189
