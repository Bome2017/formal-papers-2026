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

public import Papers.arxiv_2607_21189.CGLP
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Multiagent GLP (maGLP) Transition System (Definition 3.5)

This module formalizes Section 3.2 (Definition 3.5, `definition:maGLP`, `main.tex:441-469`) of
Ehud Shapiro, *GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI*
(`arXiv:2607.21189`), constructing maGLP as a genuine `TransactionsBasedMTS` (Definition 3.4) over
a first-order language `MaGLPLang`.

## Main definitions and results

- `MaGLPLang`: first-order language with stream constructors (`nil`, `cons`), bidirectional channel
  `ch/2`, network envelope `msg/2`, agent identifier constants `agentId a`, application symbols,
  and initial process predicate `agent/2`.
- `AgentVar`: variable space separating uniform anonymous initial slots (`anon slot`) from
  agent-owned materialized/fresh variables (`owned p slot`, `fresh p v`), allowing every agent
  to start in the literally identical initial local state `s₀ = agent(ch(_?,_), ch(_?,_))`
  (`main.tex:449`).
- `MaGLPLocalState`, `maGLPInitLocal`, `maGLPTransactions`, `maGLPEquiv`, `maGLPMTS`,
  `maGLPProtocol`: **Definition 3.5 (`definition:maGLP`)**.
- `maGLP_disjoint_closures`: all maGLP transactions have all-active participants, so
  `EquivClosure` is an equivalence relation via `equivClosure_isEquivalence`.
- `mem_atomAgentIds_of_isWriterMGU_rhs`, `AgentAgnosticProgram`: agent-ID scoping tools used for
  obliviousness (`MaGLPOblivious.lean`) and interactivity (`Grassroots.lean`).
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### maGLP First-Order Language and Variable Ownership -/

/-- Function symbols of the maGLP first-order language, parameterized by agent type `Ag` and
application-specific function symbols `AppFn`. -/
inductive MaGLPFn (Ag : Type u) (AppFn : ℕ → Type u) : ℕ → Type u
  | nil : MaGLPFn Ag AppFn 0
  | cons : MaGLPFn Ag AppFn 2
  | ch : MaGLPFn Ag AppFn 2
  | msg : MaGLPFn Ag AppFn 2
  | agentId (a : Ag) : MaGLPFn Ag AppFn 0
  | app {n : ℕ} (f : AppFn n) : MaGLPFn Ag AppFn n

/-- Relation symbols of the maGLP first-order language, containing `agent/2` plus application
predicates `AppRel`. -/
inductive MaGLPRel (AppRel : ℕ → Type v) : ℕ → Type v
  | agent : MaGLPRel AppRel 2
  | app {n : ℕ} (r : AppRel n) : MaGLPRel AppRel n

/-- First-order language of maGLP over agents `Ag` and application signature `(AppFn, AppRel)`. -/
@[expose] def MaGLPLang (Ag : Type u) (AppFn : ℕ → Type u) (AppRel : ℕ → Type v) :
    Language.{u, v} where
  Functions := MaGLPFn Ag AppFn
  Relations := MaGLPRel AppRel

/-- The four anonymous variable slots in the universal initial goal `agent(ch(_?,_), ch(_?,_))`
(`main.tex:449`). -/
inductive InitSlot : Type
  | userIn
  | userOut
  | netIn
  | netOut
  deriving DecidableEq

/-- Base variables in maGLP: anonymous initial slots (`anon`, syntactically identical across all
agents in `s₀`), materialized initial slots (`owned p slot`), and local fresh variables
(`fresh p v`). -/
inductive AgentVar (Ag : Type u) (V : Type w) : Type (max u w)
  | anon (slot : InitSlot)
  | owned (agent : Ag) (slot : InitSlot)
  | fresh (agent : Ag) (v : V)
  deriving DecidableEq

/-- Any nonempty agent universe with an infinite local variable supply has infinitely many
`AgentVar`s. -/
instance instInfiniteAgentVar {Ag : Type u} {V : Type w} [Nonempty Ag] [Infinite V] :
    Infinite (AgentVar Ag V) :=
  Infinite.of_injective (AgentVar.fresh (Classical.arbitrary Ag)) (fun _ _ h => by cases h; rfl)

/-- Owner of a base variable (`none` for unmaterialized anonymous slots, `some p` for variables
owned by agent `p`). -/
@[expose] def AgentVar.owner {Ag : Type u} {V : Type w} : AgentVar Ag V → Option Ag
  | .anon _ => none
  | .owned p _ => some p
  | .fresh p _ => some p

@[simp] theorem AgentVar.owner_anon {Ag : Type u} {V : Type w} (s : InitSlot) :
    (AgentVar.anon (Ag := Ag) (V := V) s).owner = none := rfl

@[simp] theorem AgentVar.owner_owned {Ag : Type u} {V : Type w} (p : Ag) (s : InitSlot) :
    (AgentVar.owned (V := V) p s).owner = some p := rfl

@[simp] theorem AgentVar.owner_fresh {Ag : Type u} {V : Type w} (p : Ag) (v : V) :
    (AgentVar.fresh p v).owner = some p := rfl

/-- Materialize anonymous initial slots to agent `p`'s owned slots, leaving already-owned and
fresh variables unchanged. -/
@[expose] def materializeBase {Ag : Type u} {V : Type w} (p : Ag) :
    AgentVar Ag V → AgentVar Ag V
  | .anon slot => .owned p slot
  | .owned q slot => .owned q slot
  | .fresh q v => .fresh q v

/-- Lift `materializeBase p` to `GLPVar (AgentVar Ag V)`. -/
@[expose] def materializeGLPVar {Ag : Type u} {V : Type w} (p : Ag) :
    GLPVar (AgentVar Ag V) → GLPVar (AgentVar Ag V)
  | .writer x => .writer (materializeBase p x)
  | .reader x => .reader (materializeBase p x)

theorem materializeBase_owner {Ag : Type u} {V : Type w} (p : Ag) (x : AgentVar Ag V) :
    (materializeBase p x).owner =
      match x.owner with
      | none => some p
      | some q => some q := by
  cases x <;> rfl

theorem materializeGLPVar_base {Ag : Type u} {V : Type w} (p : Ag) (v : GLPVar (AgentVar Ag V)) :
    (materializeGLPVar p v).base = materializeBase p v.base := by
  cases v <;> rfl

theorem materializeBase_of_owned {Ag : Type u} {V : Type w} (p : Ag) {x : AgentVar Ag V}
    {q : Ag} (h : x.owner = some q) : materializeBase p x = x := by
  cases x <;> simp [AgentVar.owner] at h ⊢ <;> rfl

section LangBuilders

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {α : Type w}

/-- Empty stream `[]` in `MaGLPLang`. -/
@[expose] def mgNil : (MaGLPLang Ag AppFn AppRel).Term α :=
  Term.func MaGLPFn.nil Fin.elim0

/-- Stream cons `[h | t]` in `MaGLPLang`. -/
@[expose] def mgCons (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    (MaGLPLang Ag AppFn AppRel).Term α :=
  Term.func MaGLPFn.cons ![h, t]

/-- Bidirectional channel `ch(inStream, outStream)` in `MaGLPLang`. -/
@[expose] def mgCh (inS outS : (MaGLPLang Ag AppFn AppRel).Term α) :
    (MaGLPLang Ag AppFn AppRel).Term α :=
  Term.func MaGLPFn.ch ![inS, outS]

/-- Network message envelope `msg(dest, payload)` in `MaGLPLang`. -/
@[expose] def mgMsg (dest payload : (MaGLPLang Ag AppFn AppRel).Term α) :
    (MaGLPLang Ag AppFn AppRel).Term α :=
  Term.func MaGLPFn.msg ![dest, payload]

/-- Agent identifier constant `a ∈ Π` in `MaGLPLang`. -/
@[expose] def mgAgentId (a : Ag) : (MaGLPLang Ag AppFn AppRel).Term α :=
  Term.func (MaGLPFn.agentId a) Fin.elim0

/-- Application function term in `MaGLPLang`. -/
@[expose] def mgAppFn {n : ℕ} (f : AppFn n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    (MaGLPLang Ag AppFn AppRel).Term α :=
  Term.func (MaGLPFn.app f) ts

/-- Initial process atom `agent(userCh, netCh)` in `MaGLPLang`. -/
@[expose] def mgAgent (userCh netCh : (MaGLPLang Ag AppFn AppRel).Term α) :
    Atom (MaGLPLang Ag AppFn AppRel) α :=
  ⟨2, MaGLPRel.agent, ![userCh, netCh]⟩

/-- Application predicate atom in `MaGLPLang`. -/
@[expose] def mgAppRel {n : ℕ} (r : AppRel n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    Atom (MaGLPLang Ag AppFn AppRel) α :=
  ⟨n, MaGLPRel.app r, ts⟩

@[simp] theorem isWriterTerm_mgNil {V : Type w} :
    isWriterTerm (mgNil (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (α := GLPVar V)) = false :=
  rfl

@[simp] theorem isWriterTerm_mgCons {V : Type w}
    (h t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar V)) :
    isWriterTerm (mgCons h t) = false := rfl

@[simp] theorem isWriterTerm_mgCh {V : Type w}
    (h t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar V)) :
    isWriterTerm (mgCh h t) = false := rfl

@[simp] theorem isWriterTerm_mgMsg {V : Type w}
    (d p : (MaGLPLang Ag AppFn AppRel).Term (GLPVar V)) :
    isWriterTerm (mgMsg d p) = false := rfl

@[simp] theorem isWriterTerm_mgAgentId {V : Type w} (a : Ag) :
    isWriterTerm (mgAgentId (AppFn := AppFn) (AppRel := AppRel) (α := GLPVar V) a) = false := rfl

@[simp] theorem isWriterTerm_mgAppFn {V : Type w} {n : ℕ} (f : AppFn n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term (GLPVar V)) :
    isWriterTerm (mgAppFn f ts) = false := rfl

theorem mgAgentId_inj {a b : Ag}
    (h : (mgAgentId (AppFn := AppFn) (AppRel := AppRel) (α := α) a) = mgAgentId b) : a = b := by
  cases h; rfl

theorem mgMsg_inj {d₁ d₂ p₁ p₂ : (MaGLPLang Ag AppFn AppRel).Term α}
    (h : mgMsg d₁ p₁ = mgMsg d₂ p₂) : d₁ = d₂ ∧ p₁ = p₂ := by
  have hfn : (![d₁, p₁] : Fin 2 → (MaGLPLang Ag AppFn AppRel).Term α) = ![d₂, p₂] := by
    injection h
  exact ⟨congrFun hfn 0, congrFun hfn 1⟩

theorem mgCons_inj {h₁ h₂ t₁ t₂ : (MaGLPLang Ag AppFn AppRel).Term α}
    (h : mgCons h₁ t₁ = mgCons h₂ t₂) : h₁ = h₂ ∧ t₁ = t₂ := by
  have hfn : (![h₁, t₁] : Fin 2 → (MaGLPLang Ag AppFn AppRel).Term α) = ![h₂, t₂] := by
    injection h
  exact ⟨congrFun hfn 0, congrFun hfn 1⟩

theorem termVars_mgNil :
    termVars (mgNil (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (α := α)) = [] := rfl

theorem termVars_mgAgentId (a : Ag) :
    termVars (mgAgentId (AppFn := AppFn) (AppRel := AppRel) (α := α) a) = [] := rfl

theorem termVars_mgCons (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    termVars (mgCons h t) = termVars h ++ termVars t := by
  change termVars h ++ (termVars t ++ []) = termVars h ++ termVars t
  simp

theorem termVars_mgCh (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    termVars (mgCh h t) = termVars h ++ termVars t := by
  change termVars h ++ (termVars t ++ []) = termVars h ++ termVars t
  simp

theorem termVars_mgMsg (d p : (MaGLPLang Ag AppFn AppRel).Term α) :
    termVars (mgMsg d p) = termVars d ++ termVars p := by
  change termVars d ++ (termVars p ++ []) = termVars d ++ termVars p
  simp

theorem atomVars_mgAgent (u n : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAgent u n).vars = termVars u ++ termVars n := by
  change termVars u ++ (termVars n ++ []) = termVars u ++ termVars n
  simp

theorem relabel_mgCons {β : Type*} (f : α → β)
    (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgCons h t).relabel f = mgCons (h.relabel f) (t.relabel f) := by
  unfold mgCons; simp only [Term.relabel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_mgCh {β : Type*} (f : α → β)
    (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgCh h t).relabel f = mgCh (h.relabel f) (t.relabel f) := by
  unfold mgCh; simp only [Term.relabel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_mgMsg {β : Type*} (f : α → β)
    (d p : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgMsg d p).relabel f = mgMsg (d.relabel f) (p.relabel f) := by
  unfold mgMsg; simp only [Term.relabel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_mgAgentId {β : Type*} (f : α → β) (a : Ag) :
    (mgAgentId (AppFn := AppFn) (AppRel := AppRel) a).relabel f = mgAgentId a := by
  unfold mgAgentId; simp only [Term.relabel]; congr 1; funext i; exact Fin.elim0 i

theorem relabel_mgAgent {β : Type*} (f : α → β)
    (u n : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAgent u n).relabel f = mgAgent (u.relabel f) (n.relabel f) := by
  change Atom.mk 2 (MaGLPRel.agent : (MaGLPLang Ag AppFn AppRel).Relations 2)
    (fun i => (![u, n] i).relabel f) =
    Atom.mk 2 (MaGLPRel.agent : (MaGLPLang Ag AppFn AppRel).Relations 2) ![u.relabel f, n.relabel f]
  congr 1; funext i; fin_cases i <;> rfl

theorem subst_mgCons {β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β)
    (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgCons h t).subst f = mgCons (h.subst f) (t.subst f) := by
  unfold mgCons; simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_mgCh {β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β)
    (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgCh h t).subst f = mgCh (h.subst f) (t.subst f) := by
  unfold mgCh; simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_mgMsg {β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β)
    (d p : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgMsg d p).subst f = mgMsg (d.subst f) (p.subst f) := by
  unfold mgMsg; simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_mgAgentId {β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β) (a : Ag) :
    (mgAgentId (AppFn := AppFn) (AppRel := AppRel) a).subst f = mgAgentId a := by
  unfold mgAgentId; simp only [Term.subst]; congr 1; funext i; exact Fin.elim0 i

theorem relabel_mgNil {β : Type*} (f : α → β) :
    (mgNil (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (α := α)).relabel f = mgNil := by
  unfold mgNil; simp only [Term.relabel]; congr 1; funext i; exact Fin.elim0 i

theorem relabel_mgAppFn {β : Type*} {n : ℕ} (g : α → β) (f : AppFn n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAppFn f ts).relabel g = mgAppFn f (fun i => (ts i).relabel g) := rfl

theorem relabel_mgAppRel {β : Type*} {n : ℕ} (g : α → β) (r : AppRel n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAppRel r ts).relabel g = mgAppRel r (fun i => (ts i).relabel g) := rfl

theorem subst_mgNil {β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β) :
    (mgNil (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (α := α)).subst f = mgNil := by
  unfold mgNil; simp only [Term.subst]; congr 1; funext i; exact Fin.elim0 i

theorem subst_mgAppFn {β : Type*} {n : ℕ}
    (f : α → (MaGLPLang Ag AppFn AppRel).Term β) (fn : AppFn n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAppFn fn ts).subst f = mgAppFn fn (fun i => (ts i).subst f) := rfl

theorem subst_mgAppRel {β : Type*} {n : ℕ}
    (f : α → (MaGLPLang Ag AppFn AppRel).Term β) (r : AppRel n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAppRel r ts).subst f = mgAppRel r (fun i => (ts i).subst f) := rfl

theorem subst_mgAgent {β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β)
    (u n : (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAgent u n).subst f = mgAgent (u.subst f) (n.subst f) := by
  change Atom.mk 2 (MaGLPRel.agent : (MaGLPLang Ag AppFn AppRel).Relations 2)
    (fun i => (![u, n] i).subst f) =
    Atom.mk 2 (MaGLPRel.agent : (MaGLPLang Ag AppFn AppRel).Relations 2) ![u.subst f, n.subst f]
  congr 1; funext i; fin_cases i <;> rfl

theorem termVars_mgAppFn {n : ℕ} (f : AppFn n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    termVars (mgAppFn f ts) = (List.finRange n).flatMap (fun i => termVars (ts i)) := rfl

theorem atomVars_mgAppRel {n : ℕ} (r : AppRel n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    (mgAppRel r ts).vars = (List.finRange n).flatMap (fun i => termVars (ts i)) := rfl

end LangBuilders

/-! ### Agent-ID and Variable-Owner Scoping Predicates -/

section Scoping

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- List of all `agentId` constants appearing in a `MaGLPLang` term. -/
@[expose] def termAgentIds {α : Type*} :
    (MaGLPLang Ag AppFn AppRel).Term α → List Ag
  | .var _ => []
  | .func fn ts =>
    match fn with
    | .agentId a => [a]
    | .nil => []
    | .cons => (List.finRange 2).flatMap (fun i => termAgentIds (ts i))
    | .ch => (List.finRange 2).flatMap (fun i => termAgentIds (ts i))
    | .msg => (List.finRange 2).flatMap (fun i => termAgentIds (ts i))
    | .app _ => (List.finRange _).flatMap (fun i => termAgentIds (ts i))

theorem termAgentIds_var {α : Type*} (v : α) :
    termAgentIds (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (Term.var v) = [] := rfl

theorem termAgentIds_mgAgentId {α : Type*} (a : Ag) :
    termAgentIds (mgAgentId (AppFn := AppFn) (AppRel := AppRel) (α := α) a) = [a] := rfl

theorem termAgentIds_mgNil {α : Type*} :
    termAgentIds (mgNil (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (α := α)) = [] := rfl

theorem termAgentIds_mgCons {α : Type*} (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    termAgentIds (mgCons h t) = termAgentIds h ++ termAgentIds t := by
  change termAgentIds h ++ (termAgentIds t ++ []) = termAgentIds h ++ termAgentIds t
  simp

theorem termAgentIds_mgCh {α : Type*} (h t : (MaGLPLang Ag AppFn AppRel).Term α) :
    termAgentIds (mgCh h t) = termAgentIds h ++ termAgentIds t := by
  change termAgentIds h ++ (termAgentIds t ++ []) = termAgentIds h ++ termAgentIds t
  simp

theorem termAgentIds_mgMsg {α : Type*} (d p : (MaGLPLang Ag AppFn AppRel).Term α) :
    termAgentIds (mgMsg d p) = termAgentIds d ++ termAgentIds p := by
  change termAgentIds d ++ (termAgentIds p ++ []) = termAgentIds d ++ termAgentIds p
  simp

theorem termAgentIds_mgAppFn {α : Type*} {n : ℕ} (f : AppFn n)
    (ts : Fin n → (MaGLPLang Ag AppFn AppRel).Term α) :
    termAgentIds (mgAppFn f ts) = (List.finRange n).flatMap (fun i => termAgentIds (ts i)) := rfl

theorem termAgentIds_relabel {α β : Type*} (f : α → β)
    (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    termAgentIds (t.relabel f) = termAgentIds t := by
  induction t with
  | var _ => rfl
  | func fn ts ih =>
    cases fn with
    | agentId _ => rfl
    | nil => rfl
    | cons | ch | msg | app _ =>
      simp only [Term.relabel, termAgentIds]
      apply List.flatMap_congr; intro i _; exact ih i

theorem mem_termAgentIds_subst {α β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β)
    (t : (MaGLPLang Ag AppFn AppRel).Term α) {a : Ag}
    (ha : a ∈ termAgentIds (t.subst f)) :
    a ∈ termAgentIds t ∨ ∃ v ∈ termVars t, a ∈ termAgentIds (f v) := by
  induction t with
  | var v => exact Or.inr ⟨v, List.mem_singleton.mpr rfl, ha⟩
  | func fn ts ih =>
    cases fn with
    | agentId _ => exact Or.inl ha
    | nil => simp [Term.subst, termAgentIds] at ha
    | cons | ch | msg | app _ =>
      simp only [Term.subst, termAgentIds, List.mem_flatMap] at ha
      rcases ha with ⟨i, hi, hai⟩
      rcases ih i hai with h1 | ⟨v, hv, hav⟩
      · exact Or.inl (List.mem_flatMap.mpr ⟨i, hi, h1⟩)
      · exact Or.inr ⟨v, List.mem_flatMap.mpr ⟨i, hi, hv⟩, hav⟩

theorem mem_termAgentIds_subst_of_mem {α β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β)
    (t : (MaGLPLang Ag AppFn AppRel).Term α) {a : Ag}
    (ha : a ∈ termAgentIds t) :
    a ∈ termAgentIds (t.subst f) := by
  induction t with
  | var _ => cases ha
  | func fn ts ih =>
    cases fn with
    | agentId _ => exact ha
    | nil => simp [termAgentIds] at ha
    | cons | ch | msg | app _ =>
      simp only [Term.subst, termAgentIds, List.mem_flatMap] at ha ⊢
      rcases ha with ⟨i, hi, hai⟩
      exact ⟨i, hi, ih i hai⟩

/-- Replace every occurrence of `agentId ag` in a term with `nil`. -/
private def eraseAgentIdTerm [DecidableEq Ag] (ag : Ag) {α : Type*} :
    (MaGLPLang Ag AppFn AppRel).Term α → (MaGLPLang Ag AppFn AppRel).Term α
  | .var v => .var v
  | .func fn ts =>
    match fn with
    | .agentId b => if b = ag then mgNil else .func (.agentId b) Fin.elim0
    | .nil => .func .nil Fin.elim0
    | .cons => .func .cons (fun i => eraseAgentIdTerm ag (ts i))
    | .ch => .func .ch (fun i => eraseAgentIdTerm ag (ts i))
    | .msg => .func .msg (fun i => eraseAgentIdTerm ag (ts i))
    | .app g => .func (.app g) (fun i => eraseAgentIdTerm ag (ts i))

private theorem eraseAgentIdTerm_vars [DecidableEq Ag] (ag : Ag) {α : Type*}
    (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    termVars (eraseAgentIdTerm ag t) = termVars t := by
  induction t with
  | var _ => rfl
  | func fn ts ih =>
    cases fn with
    | agentId b =>
      dsimp only [eraseAgentIdTerm]
      split <;> rfl
    | nil => rfl
    | cons | ch | msg | app _ =>
      simp only [eraseAgentIdTerm]
      change (List.finRange _).flatMap (fun i => termVars (eraseAgentIdTerm ag (ts i))) =
        (List.finRange _).flatMap (fun i => termVars (ts i))
      apply List.flatMap_congr; intro i _; exact ih i

private theorem eraseAgentIdTerm_not_mem [DecidableEq Ag] (ag : Ag) {α : Type*}
    (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    ag ∉ termAgentIds (eraseAgentIdTerm ag t) := by
  induction t with
  | var _ => simp [eraseAgentIdTerm, termAgentIds]
  | func fn ts ih =>
    cases fn with
    | agentId b =>
      dsimp only [eraseAgentIdTerm]
      split
      · simp [mgNil, termAgentIds]
      · next hne => simp [termAgentIds, Ne.symm hne]
    | nil => simp [eraseAgentIdTerm, termAgentIds]
    | cons | ch | msg | app _ =>
      simp only [eraseAgentIdTerm, termAgentIds, List.mem_flatMap, not_exists, not_and]
      intro i _
      exact ih i

private theorem eraseAgentIdTerm_eq_self [DecidableEq Ag] (ag : Ag) {α : Type*}
    (t : (MaGLPLang Ag AppFn AppRel).Term α) (hnot : ag ∉ termAgentIds t) :
    eraseAgentIdTerm ag t = t := by
  induction t with
  | var _ => rfl
  | func fn ts ih =>
    cases fn with
    | agentId b =>
      have hne : b ≠ ag := by
        intro h; subst h; exact hnot (by simp [termAgentIds])
      simp only [eraseAgentIdTerm, hne, ↓reduceIte]
      congr 1; funext i; exact Fin.elim0 i
    | nil =>
      simp only [eraseAgentIdTerm]; congr 1; funext i; exact Fin.elim0 i
    | cons | ch | msg | app _ =>
      simp only [eraseAgentIdTerm]; congr 1; funext i
      apply ih i
      intro hm
      exact hnot (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hm⟩)

private theorem eraseAgentIdTerm_subst [DecidableEq Ag] (ag : Ag) {α β : Type*}
    (f : α → (MaGLPLang Ag AppFn AppRel).Term β) (t : (MaGLPLang Ag AppFn AppRel).Term α) :
    eraseAgentIdTerm ag (t.subst f) =
      (eraseAgentIdTerm ag t).subst (fun v => eraseAgentIdTerm ag (f v)) := by
  induction t with
  | var _ => rfl
  | func fn ts ih =>
    cases fn with
    | agentId b =>
      dsimp only [Term.subst, eraseAgentIdTerm]
      split
      · simp only [mgNil, Term.subst]; congr 1; funext i; exact Fin.elim0 i
      · simp only [Term.subst]; congr 1; funext i; exact Fin.elim0 i
    | nil =>
      simp only [Term.subst, eraseAgentIdTerm]; congr 1; funext i; exact Fin.elim0 i
    | cons | ch | msg | app _ =>
      simp only [Term.subst, eraseAgentIdTerm]; congr 1; funext i; exact ih i

private theorem isWriterTerm_eraseAgentIdTerm [DecidableEq Ag] (ag : Ag) {α : Type*}
    {t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar α)} (h : isWriterTerm t = false) :
    isWriterTerm (eraseAgentIdTerm ag t) = false := by
  cases t with
  | var v => exact h
  | func fn ts =>
    cases fn with
    | agentId b => dsimp only [eraseAgentIdTerm]; split <;> rfl
    | nil | cons | ch | msg | app _ => rfl

/-- List of all `agentId` constants appearing in an atom. -/
@[expose] def atomAgentIds {α : Type*} (a : Atom (MaGLPLang Ag AppFn AppRel) α) : List Ag :=
  (List.finRange a.arity).flatMap (fun i => termAgentIds (a.args i))

theorem atomAgentIds_mgAgent {α : Type*} (u n : (MaGLPLang Ag AppFn AppRel).Term α) :
    atomAgentIds (mgAgent u n) = termAgentIds u ++ termAgentIds n := by
  change termAgentIds u ++ (termAgentIds n ++ []) = termAgentIds u ++ termAgentIds n
  simp

theorem atomAgentIds_relabel {α β : Type*} (f : α → β)
    (a : Atom (MaGLPLang Ag AppFn AppRel) α) :
    atomAgentIds (a.relabel f) = atomAgentIds a := by
  cases a with
  | mk n r args =>
    simp only [Atom.relabel_mk, atomAgentIds]
    apply List.flatMap_congr; intro i _; exact termAgentIds_relabel f (args i)

theorem mem_atomAgentIds_subst {α β : Type*} (f : α → (MaGLPLang Ag AppFn AppRel).Term β)
    (at' : Atom (MaGLPLang Ag AppFn AppRel) α) {a : Ag}
    (ha : a ∈ atomAgentIds (at'.subst f)) :
    a ∈ atomAgentIds at' ∨ ∃ v ∈ at'.vars, a ∈ termAgentIds (f v) := by
  cases at' with
  | mk n r args =>
    simp only [Atom.subst_mk, atomAgentIds, List.mem_flatMap] at ha
    rcases ha with ⟨i, hi, hai⟩
    rcases mem_termAgentIds_subst f (args i) hai with h1 | ⟨v, hv, hav⟩
    · exact Or.inl (List.mem_flatMap.mpr ⟨i, hi, h1⟩)
    · exact Or.inr ⟨v, List.mem_flatMap.mpr ⟨i, hi, hv⟩, hav⟩

/-- In ANY writer MGU `σ` of two `MaGLPLang` atoms `a` and `h`, every `agentId` appearing in any
RHS `t` of `σ` already appears in `a` or `h` (proved via the `agentId ag ↦ nil` endomorphism). -/
theorem mem_atomAgentIds_of_isWriterMGU_rhs {W : Type*} [DecidableEq W]
    {a h : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar W)}
    {σ : WriterSubst (MaGLPLang Ag AppFn AppRel) W}
    (hmgu : IsWriterMGU a h σ)
    {x : W} {t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar W)}
    (hxt : (x, t) ∈ σ.bindings) {ag : Ag} (hag : ag ∈ termAgentIds t) :
    ag ∈ atomAgentIds a ∨ ag ∈ atomAgentIds h := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotA, hnotH⟩
  let τ : WriterSubst (MaGLPLang Ag AppFn AppRel) W :=
    { bindings := σ.bindings.map (fun p => (p.1, eraseAgentIdTerm ag p.2))
      not_writer := by
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨⟨y, s⟩, hys, rfl⟩
        exact isWriterTerm_eraseAgentIdTerm ag (σ.not_writer (y, s) hys)
      joint_so := by
        have hflat : ∀ bs : List (W × (MaGLPLang Ag AppFn AppRel).Term (GLPVar W)),
            (bs.map (fun p => (p.1, eraseAgentIdTerm ag p.2))).flatMap
              (fun p => GLPVar.writer p.1 :: termVars p.2) =
            bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) := by
          intro bs
          induction bs with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.flatMap_cons, eraseAgentIdTerm_vars, ih]
        rw [hflat σ.bindings]
        exact σ.joint_so }
  have hτ_dom : τ.dom = σ.dom := by
    simp [τ, WriterSubst.dom_eq_map_fst, List.map_map, Function.comp_def]
  have hτ_toFun : ∀ v : GLPVar W, τ.toFun v = eraseAgentIdTerm ag (σ.toFun v) := by
    intro v
    cases v with
    | reader _ => rfl
    | writer y =>
      cases hl : σ.lookup y with
      | none =>
        have hnone := (σ.lookup_eq_none_iff y).mp hl
        rw [WriterSubst.toFun_writer_of_not_mem hnone,
          WriterSubst.toFun_writer_of_not_mem (hτ_dom ▸ hnone)]
        rfl
      | some s =>
        have hmem := (σ.lookup_eq_some_iff y s).mp hl
        have hmem' : (y, eraseAgentIdTerm ag s) ∈ τ.bindings :=
          List.mem_map.mpr ⟨(y, s), hmem, rfl⟩
        rw [WriterSubst.toFun_writer_of_mem hmem, WriterSubst.toFun_writer_of_mem hmem']
  have eraseAtom : ∀ e : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar W),
      ag ∉ atomAgentIds e →
      e.subst τ.toFun =
        ⟨e.arity, e.rel, fun i => eraseAgentIdTerm ag ((e.args i).subst σ.toFun)⟩ := by
    intro e hne
    cases e with
    | mk n r args =>
      simp only [Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and]
      funext i
      have hi : ag ∉ termAgentIds (args i) :=
        fun hm => hne (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hm⟩)
      rw [eraseAgentIdTerm_subst, eraseAgentIdTerm_eq_self ag (args i) hi]
      exact subst_congr_term (fun v _ => hτ_toFun v)
  have hunif_τ : a.subst τ.toFun = h.subst τ.toFun := by
    rw [eraseAtom a hnotA, eraseAtom h hnotH]
    have hu := hmgu.unifies
    cases a with
    | mk n₁ r₁ args₁ =>
      cases h with
      | mk n₂ r₂ args₂ =>
        have hn : n₁ = n₂ := congrArg Atom.arity hu
        subst hn
        simp only [Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and] at hu ⊢
        refine ⟨hu.1, ?_⟩
        funext i
        exact congrArg (eraseAgentIdTerm ag) (congrFun hu.2 i)
  obtain ⟨δ, hδ⟩ := (moreGeneralWriterSubst_iff σ τ).mp (hmgu.most_general hunif_τ)
  have hxEq := hδ (.writer x)
  rw [hτ_toFun (.writer x), WriterSubst.toFun_writer_of_mem hxt] at hxEq
  have hmem_lhs : ag ∈ termAgentIds (t.subst δ.toFun) :=
    mem_termAgentIds_subst_of_mem δ.toFun t hag
  rw [hxEq] at hmem_lhs
  exact eraseAgentIdTerm_not_mem ag t hmem_lhs

/-- List of all `agentId` constants appearing in a clause. -/
@[expose] def clauseAgentIds {α : Type*} (c : Clause (MaGLPLang Ag AppFn AppRel) α) : List Ag :=
  atomAgentIds c.head ++ c.body.flatMap atomAgentIds

theorem clauseAgentIds_relabel {α β : Type*} (f : α → β)
    (c : Clause (MaGLPLang Ag AppFn AppRel) α) :
    clauseAgentIds (c.relabel f) = clauseAgentIds c := by
  cases c with
  | mk hd bd =>
    simp only [Clause.relabel_mk, clauseAgentIds, atomAgentIds_relabel]
    congr 1
    induction bd with
    | nil => rfl
    | cons a rest ih => simp [atomAgentIds_relabel, ih]

/-- An agent-agnostic GLP program contains no hardcoded `agentId` constants in any clause. -/
def AgentAgnosticProgram (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)) : Prop :=
  ∀ c ∈ M.clauses, clauseAgentIds c = []

theorem agentAgnosticProgram_iff (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)) :
    AgentAgnosticProgram M ↔ ∀ c ∈ M.clauses, clauseAgentIds c = [] := Iff.rfl

end Scoping

/-! ### maGLP Local States, Initial State, and Transactions (Definition 3.5, `definition:maGLP`) -/

section MaGLPDef

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- Action tag recording the equivalence class of a maGLP transaction (Definition 3.5(4)). -/
inductive MaGLPAction (Ag : Type u) (AppFn : ℕ → Type u) (AppRel : ℕ → Type v)
    (V : Type w) (Id : Type z) : Type (max u v w z)
  | reduce (p : Ag) (goalId : Id) (clauseIdx : ℕ)
  | comm (p q : Ag) (var : AgentVar Ag V) (goalId : Id)
  | coldcall (p q : Ag)
      (payload : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))
  | userSend (p : Ag)
      (msg : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))

/-- Local state of an agent in maGLP: its asynchronous resolvent `(G_p, σ_p)` plus the current
network output/input and user input stream cursor variables, materialization flag, and last
transaction action tag (`none` initially). -/
structure MaGLPLocalState (Ag : Type u) (AppFn : ℕ → Type u) (AppRel : ℕ → Type v)
    (V : Type w) (Id : Type z) : Type (max u v w z) where
  /-- Local asynchronous resolvent `(G_p, σ_p)`. -/
  res : Resolvent (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) Id
  /-- Current head variable of the agent's network output stream (`_net` out). -/
  netOutVar : AgentVar Ag V
  /-- Current tail variable of the agent's network input stream (`_net` in). -/
  netInVar : AgentVar Ag V
  /-- Current tail variable of the agent's user input stream (`_user` in). -/
  userInVar : AgentVar Ag V
  /-- Whether initial anonymous slots have been materialized to agent-owned variables. -/
  materialized : Bool
  /-- Tag of the last transaction involving this agent (used for `maGLPEquiv`, Def 3.5(4)). -/
  lastAction : Option (MaGLPAction Ag AppFn AppRel V Id)

/-- Universal initial atomic goal `agent(ch(_?,_), ch(_?,_))` (`main.tex:449`). -/
@[expose] def maGLPInitAtom :
    Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)) :=
  mgAgent
    (mgCh (Term.var (.reader (.anon .userIn))) (Term.var (.writer (.anon .userOut))))
    (mgCh (Term.var (.reader (.anon .netIn))) (Term.var (.writer (.anon .netOut))))

/-- Universal initial local state `s₀ = ({agent(ch(_?,_), ch(_?,_))}, ∅)`, literally identical
for every agent `p ∈ Π` (Definition 3.2 & Definition 3.5, `main.tex:449, 455`). -/
@[expose] def maGLPInitLocal (initId : Id) : MaGLPLocalState Ag AppFn AppRel V Id where
  res := ⟨[⟨initId, maGLPInitAtom⟩], ReaderSubst.empty⟩
  netOutVar := .anon .netOut
  netInVar := .anon .netIn
  userInVar := .anon .userIn
  materialized := false
  lastAction := none

@[simp] theorem maGLPInitLocal_res (initId : Id) :
    (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) initId).res =
      ⟨[⟨initId, maGLPInitAtom⟩], ReaderSubst.empty⟩ := rfl

@[simp] theorem maGLPInitLocal_netOutVar (initId : Id) :
    (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) initId).netOutVar =
      .anon .netOut := rfl

@[simp] theorem maGLPInitLocal_netInVar (initId : Id) :
    (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) initId).netInVar =
      .anon .netIn := rfl

@[simp] theorem maGLPInitLocal_userInVar (initId : Id) :
    (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) initId).userInVar =
      .anon .userIn := rfl

@[simp] theorem maGLPInitLocal_materialized (initId : Id) :
    (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) initId).materialized =
      false := rfl

@[simp] theorem maGLPInitLocal_lastAction (initId : Id) :
    (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) initId).lastAction =
      none := rfl

theorem atomVars_maGLPInitAtom :
    (maGLPInitAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V)).vars =
      [.reader (.anon .userIn), .writer (.anon .userOut),
       .reader (.anon .netIn), .writer (.anon .netOut)] := by
  simp [maGLPInitAtom, atomVars_mgAgent, termVars_mgCh]

theorem atomAgentIds_maGLPInitAtom :
    atomAgentIds (maGLPInitAtom (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V)) = [] := by
  simp [maGLPInitAtom, atomAgentIds_mgAgent, termAgentIds_mgCh, termAgentIds_var]

/-- Materialize any unmaterialized anonymous slots in agent `p`'s local state to `owned p _`. -/
@[expose] def materializeLocal (p : Ag)
    (s : MaGLPLocalState Ag AppFn AppRel V Id) :
    MaGLPLocalState Ag AppFn AppRel V Id :=
  if s.materialized then s
  else
    { res :=
        ⟨s.res.goals.map (fun g => ⟨g.id, g.atom.relabel (materializeGLPVar p)⟩),
         ⟨fun x => (s.res.subst.map x).map (Term.relabel (materializeGLPVar p)),
          by
            intro x t hx
            cases hm : s.res.subst.map x with
            | none => simp [hm] at hx
            | some t₀ =>
              simp only [hm, Option.map_some, Option.some.injEq] at hx
              subst hx
              have hnw := s.res.subst.not_writer x t₀ hm
              cases t₀ with
              | var v => cases v <;> simp [materializeGLPVar] at hnw ⊢
              | func _ _ => rfl⟩⟩
      netOutVar := materializeBase p s.netOutVar
      netInVar := materializeBase p s.netInVar
      userInVar := materializeBase p s.userInVar
      materialized := true
      lastAction := s.lastAction }

theorem materializeLocal_of_true {p : Ag} {s : MaGLPLocalState Ag AppFn AppRel V Id}
    (h : s.materialized = true) :
    materializeLocal p s = s := by
  simp [materializeLocal, h]

@[simp] theorem materializeLocal_mk_true (p : Ag)
    (res : Resolvent (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) Id)
    (netOutVar netInVar userInVar : AgentVar Ag V)
    (lastAction : Option (MaGLPAction Ag AppFn AppRel V Id)) :
    materializeLocal p ⟨res, netOutVar, netInVar, userInVar, true, lastAction⟩ =
      ⟨res, netOutVar, netInVar, userInVar, true, lastAction⟩ := rfl

@[simp] theorem materializeLocal_materialized (p : Ag)
    (s : MaGLPLocalState Ag AppFn AppRel V Id) :
    (materializeLocal p s).materialized = true := by
  unfold materializeLocal; split <;> [assumption; rfl]

theorem materializeLocal_goals_of_false (p : Ag) {s : MaGLPLocalState Ag AppFn AppRel V Id}
    (h : s.materialized = false) :
    (materializeLocal p s).res.goals =
      s.res.goals.map (fun g => ⟨g.id, g.atom.relabel (materializeGLPVar p)⟩) := by
  simp [materializeLocal, h]

theorem materializeLocal_subst_map_of_false (p : Ag) {s : MaGLPLocalState Ag AppFn AppRel V Id}
    (h : s.materialized = false) (x : AgentVar Ag V) :
    (materializeLocal p s).res.subst.map x =
      (s.res.subst.map x).map (Term.relabel (materializeGLPVar p)) := by
  simp [materializeLocal, h]

theorem materializeLocal_netOutVar_of_false (p : Ag) {s : MaGLPLocalState Ag AppFn AppRel V Id}
    (h : s.materialized = false) :
    (materializeLocal p s).netOutVar = materializeBase p s.netOutVar := by
  simp [materializeLocal, h]

theorem materializeLocal_netInVar_of_false (p : Ag) {s : MaGLPLocalState Ag AppFn AppRel V Id}
    (h : s.materialized = false) :
    (materializeLocal p s).netInVar = materializeBase p s.netInVar := by
  simp [materializeLocal, h]

theorem materializeLocal_userInVar_of_false (p : Ag) {s : MaGLPLocalState Ag AppFn AppRel V Id}
    (h : s.materialized = false) :
    (materializeLocal p s).userInVar = materializeBase p s.userInVar := by
  simp [materializeLocal, h]

theorem materializeLocal_init (p : Ag) (initId : Id) :
    materializeLocal p (maGLPInitLocal (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel)
      (V := V) initId) =
    { res :=
        ⟨[⟨initId, mgAgent
          (mgCh (Term.var (.reader (.owned p .userIn))) (Term.var (.writer (.owned p .userOut))))
          (mgCh (Term.var (.reader (.owned p .netIn))) (Term.var (.writer (.owned p .netOut))))⟩],
         ReaderSubst.empty⟩
      netOutVar := .owned p .netOut
      netInVar := .owned p .netIn
      userInVar := .owned p .userIn
      materialized := true
      lastAction := none } := by
  simp only [materializeLocal, maGLPInitLocal, Bool.false_eq_true, ↓reduceIte, maGLPInitAtom,
    List.map_cons, List.map_nil, relabel_mgAgent, relabel_mgCh, Term.relabel, materializeGLPVar,
    materializeBase]
  rfl

/-- Helper: insert a single binding `x? := t` into a `ReaderSubst` (overwriting `x` only). -/
@[expose] def ReaderSubst.insert {L : Language.{u, v}} {W : Type w} [DecidableEq W]
    (σ : ReaderSubst L W) (x : W) (t : L.Term (GLPVar W))
    (hnot : isWriterTerm t = false) : ReaderSubst L W where
  map := fun y => if y = x then some t else σ.map y
  not_writer := by
    intro y s h
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hnot
    · simp only [hy, ↓reduceIte] at h
      exact σ.not_writer y s h

theorem ReaderSubst.insert_map_self {L : Language.{u, v}} {W : Type w} [DecidableEq W]
    (σ : ReaderSubst L W) (x : W) (t : L.Term (GLPVar W)) (hnot : isWriterTerm t = false) :
    (σ.insert x t hnot).map x = some t := by
  simp [ReaderSubst.insert]

theorem ReaderSubst.insert_map_of_ne {L : Language.{u, v}} {W : Type w} [DecidableEq W]
    (σ : ReaderSubst L W) {x y : W} (hy : y ≠ x) (t : L.Term (GLPVar W))
    (hnot : isWriterTerm t = false) :
    (σ.insert x t hnot).map y = σ.map y := by
  simp [ReaderSubst.insert, hy]

/-- Witness for a maGLP **Reduce `p`** step (Definition 3.5(1), `main.tex:457`). -/
structure MaGLPReduceStep [DecidableEq Ag] [DecidableEq V]
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (p : Ag) (s s' : MaGLPLocalState Ag AppFn AppRel V Id) : Type (max u v w z) where
  /-- Underlying cGLP Reduce step on materialized local resolvent. -/
  step : CGLPReduceData M (materializeLocal p s).res s'.res
  /-- Fresh renamed variables of the clause are owned by `p`. -/
  rename_owned : ∀ v ∈ step.clause.vars, (step.rename.onBase v.base).owner = some p
  /-- Network input stream writer is externally owned and never bound by local reduction. -/
  netIn_not_bound : (materializeLocal p s).netInVar ∉ step.mgu.dom
  /-- Non-stuttering on local resolvent. -/
  res_ne : s'.res ≠ (materializeLocal p s).res
  /-- Stream cursors are unchanged by Reduce. -/
  netOut_eq : s'.netOutVar = (materializeLocal p s).netOutVar
  netIn_eq : s'.netInVar = (materializeLocal p s).netInVar
  userIn_eq : s'.userInVar = (materializeLocal p s).userInVar
  /-- Resulting local state is materialized. -/
  mat_eq : s'.materialized = true
  /-- Action tag records agent `p`, goal identity, and clause index (Def 3.5(4)). -/
  action_eq : s'.lastAction = some (.reduce p step.goal.id step.clauseIdx)

/-- Witness for a maGLP **Communicate `p` to `q`** step (Definition 3.5(2), `main.tex:459`).
Covers both self-communication (`p = q`) and cross-agent communication (`p ≠ q`). -/
structure MaGLPCommStep [DecidableEq Ag] [DecidableEq V]
    (p q : Ag) (sp sq sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id) : Type (max u v w z) where
  /-- Index of the target goal in `q`'s materialized resolvent. -/
  goalIdx : ℕ
  /-- Target goal containing `X?`. -/
  goal : IdAtom (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) Id
  /-- `goal` sits at `goalIdx` in `q`'s materialized goals. -/
  goal_mem : (materializeLocal q sq).res.goals[goalIdx]? = some goal
  /-- The communicated variable `X`. -/
  var : AgentVar Ag V
  /-- The assigned term `T`. -/
  term : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))
  /-- `{X? := T} ∈ σ_p`. -/
  mem_subst : (materializeLocal p sp).res.subst.map var = some term
  /-- `X?` occurs in `goal.atom`. -/
  mem_goal : GLPVar.reader var ∈ goal.atom.vars
  /-- When `p = q`, `sp' = sq'` gets both `G_q{X? := T}` and `σ_p \ {X? := T}`;
  when `p ≠ q`, `sp'` keeps `G_p` with `σ_p \ {X? := T}` and `sq'` gets `G_q{X? := T}` with
  `σ_q`. -/
  goals_p_eq : sp'.res.goals =
    if p = q then
      substIdGoal (materializeLocal q sq).res.goals
        (ReaderSubst.single var term
          ((materializeLocal p sp).res.subst.not_writer var term mem_subst)).toFun
    else (materializeLocal p sp).res.goals
  subst_p_eq : sp'.res.subst = (materializeLocal p sp).res.subst.erase var
  goals_q_eq : sq'.res.goals =
    substIdGoal (materializeLocal q sq).res.goals
      (ReaderSubst.single var term
        ((materializeLocal p sp).res.subst.not_writer var term mem_subst)).toFun
  subst_q_eq : sq'.res.subst =
    if p = q then (materializeLocal p sp).res.subst.erase var
    else (materializeLocal q sq).res.subst
  /-- Non-stuttering at recipient `q`. -/
  goals_q_ne : sq'.res.goals ≠ (materializeLocal q sq).res.goals
  /-- Cursors preserved, both materialized, action tagged. -/
  netOut_p_eq : sp'.netOutVar = (materializeLocal p sp).netOutVar
  netIn_p_eq : sp'.netInVar = (materializeLocal p sp).netInVar
  userIn_p_eq : sp'.userInVar = (materializeLocal p sp).userInVar
  mat_p_eq : sp'.materialized = true
  action_p_eq : sp'.lastAction = some (.comm p q var goal.id)
  netOut_q_eq : sq'.netOutVar = (materializeLocal q sq).netOutVar
  netIn_q_eq : sq'.netInVar = (materializeLocal q sq).netInVar
  userIn_q_eq : sq'.userInVar = (materializeLocal q sq).userInVar
  mat_q_eq : sq'.materialized = true
  action_q_eq : sq'.lastAction = some (.comm p q var goal.id)

/-- Multi-step local reader resolution used by the Cold-call transition to expose a concrete
network envelope `[msg(q, payload) | nextOut?]` from the head of agent `p`'s network output
stream by consuming zero or more intermediate local bindings from `σ_p`. -/
inductive NetOutResolve [DecidableEq Ag] [DecidableEq V] :
    ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) →
    (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)) →
    ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) →
    (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)) →
    Type (max u v w)
  | refl (σ : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
      (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))) :
      NetOutResolve σ t σ t
  | step {σ σ' : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
      {t t' : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))}
      (x : AgentVar Ag V)
      (u : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))
      (hmem : σ.map x = some u)
      (hin : GLPVar.reader x ∈ termVars t)
      (hne : u ≠ Term.var (.reader x))
      (rest : NetOutResolve (σ.erase x)
        (t.subst (ReaderSubst.single x u (σ.not_writer x u hmem)).toFun) σ' t') :
      NetOutResolve σ t σ' t'

theorem NetOutResolve.subst_subset [DecidableEq Ag] [DecidableEq V]
    {σ σ' : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {t t' : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))}
    (h : NetOutResolve σ t σ' t') :
    ∀ x s, σ'.map x = some s → σ.map x = some s := by
  induction h with
  | refl _ _ => intro _ _ hx; exact hx
  | @step σ₁ _ _ _ y u _ _ _ _ ih =>
    intro x s hx
    have h1 := ih x s hx
    by_cases hxy : x = y
    · subst hxy; rw [ReaderSubst.erase_map_self] at h1; cases h1
    · rwa [ReaderSubst.erase_map_of_ne _ hxy] at h1

theorem NetOutResolve.map_none_preserved [DecidableEq Ag] [DecidableEq V]
    {σ σ' : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {t t' : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))}
    (h : NetOutResolve σ t σ' t') {x : AgentVar Ag V} (hnone : σ.map x = none) :
    σ'.map x = none := by
  cases hm : σ'.map x with
  | none => rfl
  | some s =>
    have h1 := h.subst_subset x s hm
    rw [hnone] at h1; cases h1

theorem NetOutResolve.vars_subset [DecidableEq Ag] [DecidableEq V]
    {σ σ' : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {t t' : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))}
    (h : NetOutResolve σ t σ' t') :
    ∀ v ∈ termVars t', v ∈ termVars t ∨ ∃ x u, σ.map x = some u ∧ v ∈ termVars u := by
  induction h with
  | refl _ _ => intro v hv; exact Or.inl hv
  | @step σ₁ _ t₁ _ y u hmem _ _ _ ih =>
    intro v hv
    rcases ih v hv with ht | ⟨x, s, hxs, hvs⟩
    · rw [termVars_subst, List.mem_flatMap] at ht
      rcases ht with ⟨w, hw, hvw⟩
      cases w with
      | writer z =>
        simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
        subst hvw; exact Or.inl hw
      | reader z =>
        by_cases hzy : z = y
        · subst hzy
          rw [ReaderSubst.toFun_single_reader_self] at hvw
          exact Or.inr ⟨z, u, hmem, hvw⟩
        · rw [ReaderSubst.toFun_single_reader_of_ne hzy, termVars_var, List.mem_singleton] at hvw
          subst hvw; exact Or.inl hw
    · by_cases hxy : x = y
      · subst hxy; rw [ReaderSubst.erase_map_self] at hxs; cases hxs
      · rw [ReaderSubst.erase_map_of_ne _ hxy] at hxs
        exact Or.inr ⟨x, s, hxs, hvs⟩

theorem NetOutResolve.agentIds_subset [DecidableEq Ag] [DecidableEq V]
    {σ σ' : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {t t' : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))}
    (h : NetOutResolve σ t σ' t') :
    ∀ a ∈ termAgentIds t', a ∈ termAgentIds t ∨ ∃ x u, σ.map x = some u ∧ a ∈ termAgentIds u := by
  induction h with
  | refl _ _ => intro a ha; exact Or.inl ha
  | @step σ₁ _ t₁ _ y u hmem _ _ _ ih =>
    intro a ha
    rcases ih a ha with ht | ⟨x, s, hxs, has⟩
    · rcases mem_termAgentIds_subst _ t₁ ht with ht0 | ⟨w, _, haw⟩
      · exact Or.inl ht0
      · cases w with
        | writer _ => cases haw
        | reader z =>
          by_cases hzy : z = y
          · subst hzy
            rw [ReaderSubst.toFun_single_reader_self] at haw
            exact Or.inr ⟨z, u, hmem, haw⟩
          · rw [ReaderSubst.toFun_single_reader_of_ne hzy] at haw; cases haw
    · by_cases hxy : x = y
      · subst hxy; rw [ReaderSubst.erase_map_self] at hxs; cases hxs
      · rw [ReaderSubst.erase_map_of_ne _ hxy] at hxs
        exact Or.inr ⟨x, s, hxs, has⟩

/-- Witness for a maGLP **Cold-call `p` to `q`** step (`p ≠ q`, Definition 3.5(3),
`main.tex:461`). Advances `p`'s network output stream by consuming `netOut_p? := rawOut` and
resolving any intermediate local bindings via `NetOutResolve` to
`[msg(q, payload) | nextOut?]`, and adds `msg(q, payload)` to `q`'s network input stream by
binding `netIn_q? := [msg(q, payload) | nextIn?]` in `σ_q`. -/
structure MaGLPColdCallStep [DecidableEq Ag] [DecidableEq V]
    (p q : Ag) (sp sq sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id) : Type (max u v w z) where
  /-- Sender and recipient are distinct (`p ≠ q`). -/
  ne : p ≠ q
  /-- Message payload `X` in `msg(q, X)`. -/
  payload : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))
  /-- Next network output cursor variable of `p`. -/
  nextOut : AgentVar Ag V
  /-- Fresh next network input cursor variable of `q` (owned by `q`). -/
  nextIn : AgentVar Ag V
  nextIn_owned : nextIn.owner = some q
  nextIn_ne : nextIn ≠ (materializeLocal q sq).netInVar
  nextIn_ne_userIn : nextIn ≠ (materializeLocal q sq).userInVar
  nextIn_unbound : (materializeLocal q sq).res.subst.map nextIn = none
  /-- Direct binding of `p`'s network output cursor in `σ_p`. -/
  rawOut : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))
  mem_netOut :
    (materializeLocal p sp).res.subst.map (materializeLocal p sp).netOutVar = some rawOut
  /-- Residual substitution of `p` after resolving `rawOut` to `[msg(q, payload) | nextOut?]`. -/
  resolvedSubst : ReaderSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)
  /-- Local reader-resolution derivation exposing `[msg(q, payload) | nextOut?]` from `rawOut`. -/
  resolve :
    NetOutResolve
      ((materializeLocal p sp).res.subst.erase (materializeLocal p sp).netOutVar)
      rawOut resolvedSubst
      (mgCons (mgMsg (mgAgentId q) payload) (Term.var (.reader nextOut)))
  /-- `q`'s network input stream tail is not yet bound in `σ_q`. -/
  netIn_unbound :
    (materializeLocal q sq).res.subst.map (materializeLocal q sq).netInVar = none
  /-- `p` advances its network output stream and retains `resolvedSubst`. -/
  goals_p_eq : sp'.res.goals = (materializeLocal p sp).res.goals
  subst_p_eq : sp'.res.subst = resolvedSubst
  netOut_p_eq : sp'.netOutVar = nextOut
  netIn_p_eq : sp'.netInVar = (materializeLocal p sp).netInVar
  userIn_p_eq : sp'.userInVar = (materializeLocal p sp).userInVar
  mat_p_eq : sp'.materialized = true
  action_p_eq : sp'.lastAction = some (.coldcall p q payload)
  /-- `q` adds `msg(q, payload)` to its network input stream and advances `netInVar`. -/
  goals_q_eq : sq'.res.goals = (materializeLocal q sq).res.goals
  subst_q_eq : sq'.res.subst =
    (materializeLocal q sq).res.subst.insert (materializeLocal q sq).netInVar
      (mgCons (mgMsg (mgAgentId q) payload) (Term.var (.reader nextIn)))
      (isWriterTerm_mgCons _ _)
  netOut_q_eq : sq'.netOutVar = (materializeLocal q sq).netOutVar
  netIn_q_eq : sq'.netInVar = nextIn
  userIn_q_eq : sq'.userInVar = (materializeLocal q sq).userInVar
  mat_q_eq : sq'.materialized = true
  action_q_eq : sq'.lastAction = some (.coldcall p q payload)

/-- Witness for a volitional external human **UserSend `p` `msg`** step (`main.tex:449`)
scoped to agent group `P` (the human user at machine `p ∈ P` writes a message referencing only
agents in `P` and `p`-owned variables onto `p`'s user input stream). -/
structure MaGLPUserSendStep [DecidableEq Ag] [DecidableEq V]
    (P : Finset Ag) (p : Ag)
    (s s' : MaGLPLocalState Ag AppFn AppRel V Id) : Type (max u v w z) where
  /-- Message emitted by the human operator of `p`. -/
  msg : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))
  /-- All `agentId` constants mentioned by the human user lie in `P`. -/
  msg_agents_in : ∀ a ∈ termAgentIds msg, a ∈ P
  /-- All variables in the user message are owned by `p`. -/
  msg_vars_owned : ∀ v ∈ termVars msg, v.base.owner = some p
  /-- Fresh next user input stream tail variable (owned by `p`). -/
  nextUserIn : AgentVar Ag V
  nextUserIn_owned : nextUserIn.owner = some p
  nextUserIn_ne : nextUserIn ≠ (materializeLocal p s).userInVar
  nextUserIn_ne_netIn : nextUserIn ≠ (materializeLocal p s).netInVar
  /-- Current user input stream tail is unbound in `σ_p`. -/
  userIn_unbound :
    (materializeLocal p s).res.subst.map (materializeLocal p s).userInVar = none
  goals_eq : s'.res.goals = (materializeLocal p s).res.goals
  subst_eq : s'.res.subst =
    (materializeLocal p s).res.subst.insert (materializeLocal p s).userInVar
      (mgCons msg (Term.var (.reader nextUserIn))) (isWriterTerm_mgCons _ _)
  netOut_eq : s'.netOutVar = (materializeLocal p s).netOutVar
  netIn_eq : s'.netInVar = (materializeLocal p s).netInVar
  userIn_eq : s'.userInVar = nextUserIn
  mat_eq : s'.materialized = true
  action_eq : s'.lastAction = some (.userSend p msg)

/-- Helper: every maGLP transaction strictly changes the local state of every participant. -/
private theorem maGLPReduceStep_ne [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {p : Ag} {s s' : MaGLPLocalState Ag AppFn AppRel V Id}
    (d : MaGLPReduceStep M p s s') : s' ≠ s := by
  intro hEq
  subst hEq
  by_cases hm : s'.materialized = true
  · have hmat : materializeLocal p s' = s' := by simp [materializeLocal, hm]
    exact d.res_ne (by rw [hmat])
  · exact hm d.mat_eq

private theorem maGLPCommStep_ne_p [DecidableEq Ag] [DecidableEq V]
    {p q : Ag} {sp sq sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id}
    (d : MaGLPCommStep p q sp sq sp' sq') : sp' ≠ sp := by
  intro hEq
  subst hEq
  by_cases hm : sp'.materialized = true
  · have hmat : materializeLocal p sp' = sp' := by simp [materializeLocal, hm]
    have h1 := d.mem_subst
    rw [hmat] at h1
    have h2 : sp'.res.subst.map d.var = none := by
      have hs := d.subst_p_eq
      rw [hmat] at hs
      conv_lhs => rw [hs]
      exact ReaderSubst.erase_map_self _ _
    rw [h1] at h2; cases h2
  · exact hm d.mat_p_eq

private theorem maGLPCommStep_ne_q [DecidableEq Ag] [DecidableEq V]
    {p q : Ag} {sp sq sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id}
    (d : MaGLPCommStep p q sp sq sp' sq') : sq' ≠ sq := by
  intro hEq
  subst hEq
  by_cases hm : sq'.materialized = true
  · have hmat : materializeLocal q sq' = sq' := by simp [materializeLocal, hm]
    exact d.goals_q_ne (by rw [hmat])
  · exact hm d.mat_q_eq

private theorem maGLPColdCallStep_ne_p [DecidableEq Ag] [DecidableEq V]
    {p q : Ag} {sp sq sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id}
    (d : MaGLPColdCallStep p q sp sq sp' sq') : sp' ≠ sp := by
  intro hEq
  subst hEq
  by_cases hm : sp'.materialized = true
  · have hmat : materializeLocal p sp' = sp' := by simp [materializeLocal, hm]
    have h1 := d.mem_netOut
    rw [hmat] at h1
    have h2 : sp'.res.subst.map sp'.netOutVar = none := by
      have hs := d.subst_p_eq
      rw [hs]
      have hnone := d.resolve.map_none_preserved (ReaderSubst.erase_map_self _ _)
      rwa [hmat] at hnone
    rw [h1] at h2; cases h2
  · exact hm d.mat_p_eq

private theorem maGLPColdCallStep_ne_q [DecidableEq Ag] [DecidableEq V]
    {p q : Ag} {sp sq sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id}
    (d : MaGLPColdCallStep p q sp sq sp' sq') : sq' ≠ sq := by
  intro hEq
  subst hEq
  by_cases hm : sq'.materialized = true
  · have hmat : materializeLocal q sq' = sq' := by simp [materializeLocal, hm]
    have hne := d.nextIn_ne
    rw [hmat, ← d.netIn_q_eq] at hne
    exact hne rfl
  · exact hm d.mat_q_eq

private theorem maGLPUserSendStep_ne [DecidableEq Ag] [DecidableEq V]
    {P : Finset Ag} {p : Ag} {s s' : MaGLPLocalState Ag AppFn AppRel V Id}
    (d : MaGLPUserSendStep P p s s') : s' ≠ s := by
  intro hEq
  subst hEq
  by_cases hm : s'.materialized = true
  · have hmat : materializeLocal p s' = s' := by simp [materializeLocal, hm]
    have hne := d.nextUserIn_ne
    rw [hmat, ← d.userIn_eq] at hne
    exact hne rfl
  · exact hm d.mat_eq

/-- Set of maGLP atomic transactions `R_P` over agent group `P` and GLP program `M`
(Definition 3.5, `definition:maGLP`, including volitional `UserSend` per `main.tex:449`). -/
@[expose] def maGLPTransactions [DecidableEq Ag] [DecidableEq V]
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (P : Finset Ag) :
    Set (TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id)) :=
  { t |
    (∃ (p : Ag) (hp : t.participants = {p}),
      Nonempty (MaGLPReduceStep M p
        (t.tx.src ⟨p, hp ▸ Finset.mem_singleton_self p⟩)
        (t.tx.dst ⟨p, hp ▸ Finset.mem_singleton_self p⟩))) ∨
    (∃ (p q : Ag) (hpq : t.participants = {p, q}),
      Nonempty (MaGLPCommStep p q
        (t.tx.src ⟨p, hpq ▸ Finset.mem_insert_self p {q}⟩)
        (t.tx.src ⟨q, hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩)
        (t.tx.dst ⟨p, hpq ▸ Finset.mem_insert_self p {q}⟩)
        (t.tx.dst ⟨q, hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩))) ∨
    (∃ (p q : Ag) (hpq : t.participants = {p, q}),
      Nonempty (MaGLPColdCallStep p q
        (t.tx.src ⟨p, hpq ▸ Finset.mem_insert_self p {q}⟩)
        (t.tx.src ⟨q, hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩)
        (t.tx.dst ⟨p, hpq ▸ Finset.mem_insert_self p {q}⟩)
        (t.tx.dst ⟨q, hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩))) ∨
    (∃ (p : Ag) (hp : t.participants = {p}),
      Nonempty (MaGLPUserSendStep P p
        (t.tx.src ⟨p, hp ▸ Finset.mem_singleton_self p⟩)
        (t.tx.dst ⟨p, hp ▸ Finset.mem_singleton_self p⟩))) }

theorem maGLPTransactions_mono [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {P P' : Finset Ag} (hsub : P ⊆ P') :
    maGLPTransactions (Id := Id) M P ⊆ maGLPTransactions M P' := by
  intro t ht
  rcases ht with h1 | h2 | h3 | ⟨p, hp, ⟨d⟩⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨p, hp, ⟨{
      msg := d.msg
      msg_agents_in := fun a ha => hsub (d.msg_agents_in a ha)
      msg_vars_owned := d.msg_vars_owned
      nextUserIn := d.nextUserIn
      nextUserIn_owned := d.nextUserIn_owned
      nextUserIn_ne := d.nextUserIn_ne
      nextUserIn_ne_netIn := d.nextUserIn_ne_netIn
      userIn_unbound := d.userIn_unbound
      goals_eq := d.goals_eq
      subst_eq := d.subst_eq
      netOut_eq := d.netOut_eq
      netIn_eq := d.netIn_eq
      userIn_eq := d.userIn_eq
      mat_eq := d.mat_eq
      action_eq := d.action_eq }⟩⟩))

/-- Every maGLP transaction is all-active (every participant strictly changes local state). -/
theorem maGLPTransactions_allActive [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)} {P : Finset Ag}
    {t : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id)}
    (ht : t ∈ maGLPTransactions M P) :
    t.AllActive := by
  intro ⟨x, hx⟩
  rcases ht with ⟨p, hp, ⟨d⟩⟩ | ⟨p, q, hpq, ⟨d⟩⟩ | ⟨p, q, hpq, ⟨d⟩⟩ | ⟨p, hp, ⟨d⟩⟩
  · have hxp : x = p := Finset.mem_singleton.mp (hp ▸ hx)
    subst hxp; exact (maGLPReduceStep_ne d).symm
  · have hxpq : x = p ∨ x = q := by
      have := hpq ▸ hx; simpa using this
    rcases hxpq with rfl | rfl
    · exact (maGLPCommStep_ne_p d).symm
    · exact (maGLPCommStep_ne_q d).symm
  · have hxpq : x = p ∨ x = q := by
      have := hpq ▸ hx; simpa using this
    rcases hxpq with rfl | rfl
    · exact (maGLPColdCallStep_ne_p d).symm
    · exact (maGLPColdCallStep_ne_q d).symm
  · have hxp : x = p := Finset.mem_singleton.mp (hp ▸ hx)
    subst hxp; exact (maGLPUserSendStep_ne d).symm

/-- Disjointness of closures for maGLP transactions (follows directly from
`eq_of_inClosure_allActive` in `TransitionSystem.lean`). -/
theorem maGLP_disjoint_closures [DecidableEq Ag] [DecidableEq V]
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)) (P : Finset Ag)
    {t₁ t₂ : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id)}
    {hsub₁ : t₁.participants ⊆ P} {hsub₂ : t₂.participants ⊆ P}
    {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (ht₁ : t₁ ∈ maGLPTransactions M P) (ht₂ : t₂ ∈ maGLPTransactions M P)
    (hcl₁ : InClosure t₁ hsub₁ c c') (hcl₂ : InClosure t₂ hsub₂ c c') :
    t₁ = t₂ :=
  eq_of_inClosure_allActive (maGLPTransactions_allActive ht₁) (maGLPTransactions_allActive ht₂)
    hcl₁ hcl₂

/-- maGLP transaction equivalence `~` (Definition 3.5(4), `main.tex:463`): relates two
transactions iff they share the same participant set and perform the same tagged action (same
agent/goal/clause for Reduce, same sender/receiver/variable/goal for Communicate, same
sender/receiver/payload for Cold-call, same agent/message for UserSend). -/
def maGLPEquiv
    (t₁ t₂ : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id)) : Prop :=
  ∃ h : t₁.participants = t₂.participants,
    ∀ x : t₁.participants,
      (t₁.tx.dst x).lastAction = (t₂.tx.dst ⟨x.1, h ▸ x.2⟩).lastAction

theorem maGLPEquiv_isEquivalence :
    Equivalence
      (maGLPEquiv (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V) (Id := Id)) := by
  refine ⟨fun t => ⟨rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rintro t₁ t₂ ⟨h, ha⟩
    refine ⟨h.symm, fun x => (ha ⟨x.1, h.symm ▸ x.2⟩).symm⟩
  · rintro t₁ t₂ t₃ ⟨h₁, ha₁⟩ ⟨h₂, ha₂⟩
    refine ⟨h₁.trans h₂, fun x => (ha₁ x).trans (ha₂ ⟨x.1, h₁ ▸ x.2⟩)⟩

theorem maGLPEquiv_participants
    {t₁ t₂ : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id)}
    (h : maGLPEquiv t₁ t₂) : t₁.participants = t₂.participants := h.1

/-- Mandatory transactions in maGLP: Reduce, Communicate, and Cold-call are mandatory (subject to
weak fairness / liveness), while external human `UserSend` inputs are volitional (`main.tex:449,
587`). -/
@[expose] def maGLPMandatoryTx
    (t : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id)) : Prop :=
  ∀ x : t.participants, ∀ p m, (t.tx.dst x).lastAction ≠ some (.userSend p m)

theorem maGLPMandatoryTx_respects
    {t₁ t₂ : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id)}
    (h : maGLPEquiv t₁ t₂) : maGLPMandatoryTx t₁ ↔ maGLPMandatoryTx t₂ := by
  rcases h with ⟨hp, ha⟩
  constructor
  · intro hm x p m
    have := hm ⟨x.1, hp.symm ▸ x.2⟩ p m
    rwa [ha ⟨x.1, hp.symm ▸ x.2⟩] at this
  · intro hm x p m
    have := hm ⟨x.1, hp ▸ x.2⟩ p m
    rwa [← ha x] at this

/-- **Definition 3.5 (`definition:maGLP`, `main.tex:454-465`)**:
The maGLP transactions-based multiagent transition system over finite agent set `P`, GLP program
`M`, and universal initial goal identifier `initId`. -/
@[expose] def maGLPMTS [DecidableEq Ag] [DecidableEq V]
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (initId : Id) (P : Finset Ag) :
    MultiagentTS P (MaGLPLocalState Ag AppFn AppRel V Id) :=
  TransactionsBasedMTS P (maGLPInitLocal initId) (maGLPTransactions M P)
    maGLPEquiv maGLPEquiv_isEquivalence (maGLP_disjoint_closures M P)
    maGLPMandatoryTx maGLPMandatoryTx_respects

/-- The maGLP protocol as a family of multiagent transition systems parameterized by nonempty
finite agent groups `P` (Section 3.2 & Section 5). -/
@[expose] def maGLPProtocol [DecidableEq Ag] [DecidableEq V]
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (initId : Id) :
    Protocol Ag (MaGLPLocalState Ag AppFn AppRel V Id) where
  initLocal := maGLPInitLocal initId
  mts := fun P _ => maGLPMTS M initId P
  initLocal_eq := fun _ _ => rfl

end MaGLPDef

end Papers.arxiv_2607_21189
