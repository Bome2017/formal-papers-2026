module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Positive Datalog: Syntax, Active-Domain Semantics, Kleene Fixpoint, and Proof Trees

Formalizes Section 2 of *Causality and Minimal Supports in Recursive Datalog*
(`arXiv:2607.16443`, `main.tex:142-175`), plus finite proof-tree unfoldings (`main.tex:520-522`)
and nonrecursiveness (`main.tex:625-628`).

## Main definitions

* `Papers.arxiv_2607_16443.Signature`: relational signature partitioned into extensional (`EDB`)
  and intensional (`IDB`) predicates with fixed arities (allowing nullary intensional predicates).
* `Papers.arxiv_2607_16443.Term`, `Atom`, `Rule`, `Program`: positive range-restricted Datalog
  rules and finite programs.
* `Papers.arxiv_2607_16443.adom`, `intensionalHerbrandBase`: active domain and finite intensional
  Herbrand base `B^IDB_{Π, D}`.
* `Papers.arxiv_2607_16443.immediateConsequence`, `kleeneSeq`, `leastFixpoint`, `Entails`:
  active-domain immediate-consequence operator `T_{Π, D}`, Kleene iteration, least fixpoint, and
  entailment `Π ∪ D ⊨ A`.
* `Papers.arxiv_2607_16443.ProofTree`: finite proof-tree unfoldings for positive Datalog.
* `Papers.arxiv_2607_16443.IsNonrecursive`: acyclicity of the intensional predicate dependency
  graph.

## Main results

* `Papers.arxiv_2607_16443.kleeneSeq_stabilizes`: the Kleene sequence stabilizes after finitely
  many steps at a fixpoint of `T_{Π, D}`.
* `Papers.arxiv_2607_16443.leastFixpoint_eq_lfp`: the Kleene union coincides with Tarski's least
  fixpoint `OrderHom.lfp` of `T_{Π, D}`.
* `Papers.arxiv_2607_16443.entails_mono`: monotonicity of positive Datalog entailment in the
  extensional database.
* `Papers.arxiv_2607_16443.nonempty_proofTree_iff_entails`: soundness and completeness of finite
  proof trees for positive Datalog entailment.
-/

public section

namespace Papers.arxiv_2607_16443

universe u v w t

/-- A relational signature partitioned into extensional predicates (`EDB`) and a finite set of
intensional predicates (`IDB`), each equipped with a fixed arity. Nullary predicates (`arity = 0`)
are permitted (`main.tex:146-152`). -/
structure Signature where
  /-- Extensional (database) predicate symbols `Σ_E`. -/
  EDB : Type u
  /-- Intensional (derived) predicate symbols `Σ_I`. -/
  IDB : Type v
  /-- Arity of each extensional predicate symbol. -/
  edbArity : EDB → ℕ
  /-- Arity of each intensional predicate symbol. -/
  idbArity : IDB → ℕ
  /-- Decidable equality on extensional predicate symbols. -/
  [decEqEDB : DecidableEq EDB]
  /-- Decidable equality on intensional predicate symbols. -/
  [decEqIDB : DecidableEq IDB]
  /-- Finiteness of the set of intensional predicate symbols. -/
  [fintypeIDB : Fintype IDB]

/-- Every `Signature` equips its extensional predicate type with decidable equality. -/
instance Signature.instDecidableEqEDB (Sig : Signature) : DecidableEq Sig.EDB := Sig.decEqEDB

/-- Every `Signature` equips its intensional predicate type with decidable equality. -/
instance Signature.instDecidableEqIDB (Sig : Signature) : DecidableEq Sig.IDB := Sig.decEqIDB

/-- Every `Signature` has finitely many intensional predicate symbols. -/
instance Signature.instFintypeIDB (Sig : Signature) : Fintype Sig.IDB := Sig.fintypeIDB

/-- A function-free Datalog term: either a variable or a constant. -/
inductive Term (Var : Type w) (Const : Type t) where
  /-- A variable term. -/
  | var : Var → Term Var Const
  /-- A constant term. -/
  | const : Const → Term Var Const
  deriving DecidableEq, Repr

namespace Term

variable {Var : Type w} {Const : Type t}

/-- Evaluate a term under a variable valuation `ν : Var → Const`. -/
@[expose] def eval (ν : Var → Const) : Term Var Const → Const
  | .var x => ν x
  | .const c => c

@[simp] theorem eval_var (ν : Var → Const) (x : Var) : (Term.var x).eval ν = ν x := by rfl

@[simp] theorem eval_const (ν : Var → Const) (c : Const) :
    (Term.const (Var := Var) c).eval ν = c := by rfl

/-- The finite set of constants occurring in a term. -/
def consts : Term Var Const → Finset Const
  | .var _ => ∅
  | .const c => {c}

@[simp] theorem consts_var (x : Var) :
    (Term.var (Const := Const) x).consts = ∅ := by rfl

@[simp] theorem consts_const (c : Const) :
    (Term.const (Var := Var) c).consts = {c} := by rfl

end Term

/-- An atom `P(t₁, ..., t_k)` over predicate type `P` with arity function `arity` and arguments
in `T`. -/
structure Atom (P : Type u) (arity : P → ℕ) (T : Type v) where
  /-- Predicate symbol. -/
  pred : P
  /-- Tuple of `arity pred` arguments. -/
  args : Fin (arity pred) → T

namespace Atom

variable {P : Type u} {arity : P → ℕ} {T : Type v} {T' : Type w}

instance instDecidableEq [DecidableEq P] [DecidableEq T] : DecidableEq (Atom P arity T) :=
  fun a b =>
    if hp : a.pred = b.pred then
      match a, b, hp with
      | ⟨_, xs⟩, ⟨_, ys⟩, rfl =>
        if hxs : xs = ys then isTrue (by subst hxs; rfl)
        else isFalse (fun h => hxs (by cases h; rfl))
    else isFalse (fun h => hp (congrArg Atom.pred h))

theorem mk_eq_mk_iff {p : P} {xs ys : Fin (arity p) → T} :
    Atom.mk (arity := arity) p xs = Atom.mk p ys ↔ xs = ys := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

/-- Apply a function to every argument of an atom. -/
@[expose] def map (f : T → T') (a : Atom P arity T) : Atom P arity T' where
  pred := a.pred
  args := f ∘ a.args

@[simp] theorem map_pred (f : T → T') (a : Atom P arity T) : (a.map f).pred = a.pred := rfl

@[simp] theorem map_args (f : T → T') (a : Atom P arity T) (i : Fin (arity a.pred)) :
    (a.map f).args i = f (a.args i) := rfl

/-- Evaluate a term atom under a valuation `ν : Var → Const`. -/
@[expose] def eval {Var : Type w} {Const : Type t} (ν : Var → Const)
    (a : Atom P arity (Term Var Const)) : Atom P arity Const :=
  a.map (Term.eval ν)

@[simp] theorem eval_pred {Var : Type w} {Const : Type t} (ν : Var → Const)
    (a : Atom P arity (Term Var Const)) : (a.eval ν).pred = a.pred := rfl

@[simp] theorem eval_args {Var : Type w} {Const : Type t} (ν : Var → Const)
    (a : Atom P arity (Term Var Const)) (i : Fin (arity a.pred)) :
    (a.eval ν).args i = (a.args i).eval ν := rfl

/-- The finite set of constants appearing in a ground atom. -/
def consts [DecidableEq T] (a : Atom P arity T) : Finset T :=
  Finset.univ.image a.args

theorem mem_consts_iff [DecidableEq T] {a : Atom P arity T} {c : T} :
    c ∈ a.consts ↔ ∃ i, a.args i = c := by
  simp [consts]

/-- The finite set of constants appearing explicitly in a term atom. -/
def termConsts {Var : Type w} {Const : Type t} [DecidableEq Const]
    (a : Atom P arity (Term Var Const)) : Finset Const :=
  Finset.univ.biUnion fun i => (a.args i).consts

theorem mem_termConsts_iff {Var : Type w} {Const : Type t} [DecidableEq Const]
    {a : Atom P arity (Term Var Const)} {c : Const} :
    c ∈ a.termConsts ↔ ∃ i, a.args i = .const c := by
  simp only [termConsts, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    cases h : a.args i with
    | var v => simp [h] at hi
    | const d =>
      simp only [h, Term.consts_const, Finset.mem_singleton] at hi
      exact ⟨i, by rw [h, hi]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi]⟩

/-- Predicate stating that variable `v` occurs in a term atom. -/
def HasVar {Var : Type w} {Const : Type t} (v : Var)
    (a : Atom P arity (Term Var Const)) : Prop :=
  ∃ i, a.args i = .var v

theorem hasVar_iff {Var : Type w} {Const : Type t} {v : Var}
    {a : Atom P arity (Term Var Const)} :
    a.HasVar v ↔ ∃ i, a.args i = .var v := by rfl

theorem mem_consts_eval_of_mem_termConsts {Var : Type w} {Const : Type t} [DecidableEq Const]
    {a : Atom P arity (Term Var Const)} {ν : Var → Const} {c : Const}
    (hc : c ∈ a.termConsts) : c ∈ (a.eval ν).consts := by
  obtain ⟨i, hi⟩ := mem_termConsts_iff.mp hc
  exact mem_consts_iff.mpr ⟨i, by simp [hi]⟩

theorem eval_var_mem_consts {Var : Type w} {Const : Type t} [DecidableEq Const]
    {a : Atom P arity (Term Var Const)} {ν : Var → Const} {v : Var}
    (hv : a.HasVar v) : ν v ∈ (a.eval ν).consts := by
  obtain ⟨i, hi⟩ := hv
  exact mem_consts_iff.mpr ⟨i, by simp [hi]⟩

end Atom

/-- A ground extensional atom over signature `Sig`. -/
abbrev EdbAtom (Sig : Signature.{u, v}) (Const : Type t) :=
  Atom Sig.EDB Sig.edbArity Const

/-- A ground intensional atom over signature `Sig`. -/
abbrev IdbAtom (Sig : Signature.{u, v}) (Const : Type t) :=
  Atom Sig.IDB Sig.idbArity Const

/-- A ground atom over `Σ_E ∪ Σ_I`, tagged as extensional (`Sum.inl`) or intensional (`Sum.inr`). -/
abbrev GroundAtom (Sig : Signature.{u, v}) (Const : Type t) :=
  EdbAtom Sig Const ⊕ IdbAtom Sig Const

/-- An extensional atom whose arguments are Datalog terms. -/
abbrev EdbTermAtom (Sig : Signature.{u, v}) (Var : Type w) (Const : Type t) :=
  Atom Sig.EDB Sig.edbArity (Term Var Const)

/-- An intensional atom whose arguments are Datalog terms. -/
abbrev IdbTermAtom (Sig : Signature.{u, v}) (Var : Type w) (Const : Type t) :=
  Atom Sig.IDB Sig.idbArity (Term Var Const)

/-- A term atom over `Σ_E ∪ Σ_I`. -/
abbrev TermAtom (Sig : Signature.{u, v}) (Var : Type w) (Const : Type t) :=
  EdbTermAtom Sig Var Const ⊕ IdbTermAtom Sig Var Const

/-- A finite extensional database instance `D` over `Σ_E`. -/
abbrev Database (Sig : Signature.{u, v}) (Const : Type t) :=
  Finset (EdbAtom Sig Const)

section AtomsAndRules

variable {Sig : Signature.{u, v}} {Var : Type w} {Const : Type t}

/-- Evaluate a term atom under a valuation `ν : Var → Const`. -/
@[expose] def evalTermAtom (ν : Var → Const) :
    TermAtom Sig Var Const → GroundAtom Sig Const :=
  Sum.map (Atom.eval ν) (Atom.eval ν)

@[simp] theorem evalTermAtom_inl (ν : Var → Const) (e : EdbTermAtom Sig Var Const) :
    evalTermAtom ν (.inl e) = .inl (e.eval ν) := by rfl

@[simp] theorem evalTermAtom_inr (ν : Var → Const) (i : IdbTermAtom Sig Var Const) :
    evalTermAtom ν (.inr i) = .inr (i.eval ν) := by rfl

/-- The finite set of constants occurring in a ground atom. -/
def groundAtomConsts [DecidableEq Const] : GroundAtom Sig Const → Finset Const :=
  Sum.elim Atom.consts Atom.consts

@[simp] theorem groundAtomConsts_inl [DecidableEq Const] (e : EdbAtom Sig Const) :
    groundAtomConsts (.inl e : GroundAtom Sig Const) = e.consts := by rfl

@[simp] theorem groundAtomConsts_inr [DecidableEq Const] (i : IdbAtom Sig Const) :
    groundAtomConsts (.inr i : GroundAtom Sig Const) = i.consts := by rfl

/-- The finite set of explicit constants occurring in a term atom. -/
def termAtomConsts [DecidableEq Const] : TermAtom Sig Var Const → Finset Const :=
  Sum.elim Atom.termConsts Atom.termConsts

@[simp] theorem termAtomConsts_inl [DecidableEq Const] (e : EdbTermAtom Sig Var Const) :
    termAtomConsts (.inl e : TermAtom Sig Var Const) = e.termConsts := by rfl

@[simp] theorem termAtomConsts_inr [DecidableEq Const] (i : IdbTermAtom Sig Var Const) :
    termAtomConsts (.inr i : TermAtom Sig Var Const) = i.termConsts := by rfl

/-- Predicate stating that variable `v` occurs in a term atom. -/
def TermAtomHasVar (v : Var) : TermAtom Sig Var Const → Prop
  | .inl e => e.HasVar v
  | .inr i => i.HasVar v

@[simp] theorem termAtomHasVar_inl (v : Var) (e : EdbTermAtom Sig Var Const) :
    TermAtomHasVar v (.inl e) ↔ e.HasVar v := by rfl

@[simp] theorem termAtomHasVar_inr (v : Var) (i : IdbTermAtom Sig Var Const) :
    TermAtomHasVar v (.inr i) ↔ i.HasVar v := by rfl

/-- A safe (range-restricted) positive Datalog rule `H(t̄) ← B₁(t̄₁), ..., Bₘ(t̄ₘ)`:
every variable occurring in the head also occurs in the body (`main.tex:144-148`). -/
structure Rule (Sig : Signature.{u, v}) (Var : Type w) (Const : Type t) where
  /-- The intensional head atom `H(t̄)`. -/
  head : IdbTermAtom Sig Var Const
  /-- The finite list of body atoms `B₁(t̄₁), ..., Bₘ(t̄ₘ)` (`m ≥ 0`). -/
  body : List (TermAtom Sig Var Const)
  /-- Safety: every variable occurring in the head occurs in at least one body atom. -/
  safe : ∀ v : Var, head.HasVar v → ∃ b ∈ body, TermAtomHasVar v b

namespace Rule

@[ext] theorem ext {r₁ r₂ : Rule Sig Var Const}
    (hhead : r₁.head = r₂.head) (hbody : r₁.body = r₂.body) : r₁ = r₂ := by
  cases r₁; cases r₂; cases hhead; cases hbody; rfl

instance instDecidableEq [DecidableEq Var] [DecidableEq Const] :
    DecidableEq (Rule Sig Var Const) :=
  fun r₁ r₂ =>
    if hh : r₁.head = r₂.head then
      if hb : r₁.body = r₂.body then isTrue (Rule.ext hh hb)
      else isFalse (fun h => hb (congrArg Rule.body h))
    else isFalse (fun h => hh (congrArg Rule.head h))

/-- Predicate stating that variable `v` occurs in the body (equivalently, anywhere) of rule `r`. -/
def HasVar (r : Rule Sig Var Const) (v : Var) : Prop :=
  ∃ b ∈ r.body, TermAtomHasVar v b

theorem hasVar_iff {r : Rule Sig Var Const} {v : Var} :
    r.HasVar v ↔ ∃ b ∈ r.body, TermAtomHasVar v b := by rfl

/-- The finite set of constants explicitly occurring in a rule. -/
def consts [DecidableEq Const] (r : Rule Sig Var Const) : Finset Const :=
  r.head.termConsts ∪ r.body.foldr (fun b acc => termAtomConsts b ∪ acc) ∅

theorem head_termConsts_subset [DecidableEq Const] (r : Rule Sig Var Const) :
    r.head.termConsts ⊆ r.consts :=
  Finset.subset_union_left

private theorem mem_foldr_union_iff [DecidableEq Const] (l : List (TermAtom Sig Var Const))
    (c : Const) :
    c ∈ l.foldr (fun b acc => termAtomConsts b ∪ acc) ∅ ↔
      ∃ b ∈ l, c ∈ termAtomConsts b := by
  induction l with
  | nil => simp
  | cons b bs ih => simp [ih]

theorem body_termConsts_subset [DecidableEq Const] {r : Rule Sig Var Const}
    {b : TermAtom Sig Var Const} (hb : b ∈ r.body) : termAtomConsts b ⊆ r.consts := by
  intro c hc
  exact Finset.mem_union_right _ ((mem_foldr_union_iff r.body c).mpr ⟨b, hb, hc⟩)

end Rule

/-- A positive Datalog program is a finite set of safe positive Datalog rules (`main.tex:151`). -/
abbrev Program (Sig : Signature.{u, v}) (Var : Type w) (Const : Type t) :=
  Finset (Rule Sig Var Const)

/-- Constants explicitly occurring in a positive Datalog program `P`. -/
def progConsts [DecidableEq Const] (P : Program Sig Var Const) : Finset Const :=
  P.biUnion Rule.consts

/-- Constants occurring in a finite extensional database `D`. -/
def dbConsts [DecidableEq Const] (D : Database Sig Const) : Finset Const :=
  D.biUnion Atom.consts

/-- Active domain `adom(P, D)`: the finite set of constants occurring in `P` or `D`
(`main.tex:152-153`). -/
def adom [DecidableEq Const] (P : Program Sig Var Const) (D : Database Sig Const) :
    Finset Const :=
  progConsts P ∪ dbConsts D

theorem adom_mono [DecidableEq Const] (P : Program Sig Var Const)
    {D₁ D₂ : Database Sig Const} (h : D₁ ⊆ D₂) :
    adom P D₁ ⊆ adom P D₂ := by
  intro c hc
  rcases Finset.mem_union.mp hc with hP | hD
  · exact Finset.mem_union_left _ hP
  · refine Finset.mem_union_right _ ?_
    obtain ⟨e, he, hce⟩ := Finset.mem_biUnion.mp hD
    exact Finset.mem_biUnion.mpr ⟨e, h he, hce⟩

theorem rule_consts_subset_adom [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} {r : Rule Sig Var Const} (hr : r ∈ P) :
    r.consts ⊆ adom P D :=
  (Finset.subset_biUnion_of_mem Rule.consts hr).trans Finset.subset_union_left

theorem dbAtom_consts_subset_adom [DecidableEq Const] (P : Program Sig Var Const)
    {D : Database Sig Const} {e : EdbAtom Sig Const} (he : e ∈ D) :
    e.consts ⊆ adom P D :=
  (Finset.subset_biUnion_of_mem Atom.consts he).trans Finset.subset_union_right

/-- The finite intensional Herbrand base `B^IDB_{P, D}`: all ground intensional atoms whose
constants belong to `adom(P, D)` (`main.tex:154-162`). -/
def intensionalHerbrandBase [DecidableEq Const]
    (P : Program Sig Var Const) (D : Database Sig Const) : Finset (IdbAtom Sig Const) :=
  Finset.univ.biUnion fun p : Sig.IDB =>
    (Fintype.piFinset fun _ : Fin (Sig.idbArity p) => adom P D).image fun args => ⟨p, args⟩

theorem mem_intensionalHerbrandBase_iff [DecidableEq Const]
    {P : Program Sig Var Const} {D : Database Sig Const} {a : IdbAtom Sig Const} :
    a ∈ intensionalHerbrandBase P D ↔ a.consts ⊆ adom P D := by
  simp only [intensionalHerbrandBase, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨p, args, hargs, rfl⟩ c hc
    obtain ⟨i, rfl⟩ := Atom.mem_consts_iff.mp hc
    exact hargs i
  · intro h
    refine ⟨a.pred, a.args, fun i => h (Atom.mem_consts_iff.mpr ⟨i, rfl⟩), rfl⟩

/-- Satisfaction of a single rule body atom under valuation `ν` over `D ∪ I`. -/
def BodyAtomSatisfied (D : Database Sig Const) (I : Set (IdbAtom Sig Const))
    (ν : Var → Const) : TermAtom Sig Var Const → Prop
  | .inl e => e.eval ν ∈ D
  | .inr i => i.eval ν ∈ I

@[simp] theorem bodyAtomSatisfied_inl (D : Database Sig Const) (I : Set (IdbAtom Sig Const))
    (ν : Var → Const) (e : EdbTermAtom Sig Var Const) :
    BodyAtomSatisfied D I ν (.inl e) ↔ e.eval ν ∈ D := by rfl

@[simp] theorem bodyAtomSatisfied_inr (D : Database Sig Const) (I : Set (IdbAtom Sig Const))
    (ν : Var → Const) (i : IdbTermAtom Sig Var Const) :
    BodyAtomSatisfied D I ν (.inr i) ↔ i.eval ν ∈ I := by rfl

/-- Active-domain immediate-consequence operator `T_{P, D}` (`main.tex:165-168`):
intensional atoms derivable by one active-domain ground rule application over `D ∪ I`. -/
def immediateConsequence [DecidableEq Const] (P : Program Sig Var Const) (D : Database Sig Const)
    (I : Set (IdbAtom Sig Const)) : Set (IdbAtom Sig Const) :=
  { B | ∃ r ∈ P, ∃ ν : Var → Const,
      (∀ v, r.HasVar v → ν v ∈ adom P D) ∧
      (∀ b ∈ r.body, BodyAtomSatisfied D I ν b) ∧
      r.head.eval ν = B }

theorem mem_immediateConsequence_iff [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} {I : Set (IdbAtom Sig Const)} {B : IdbAtom Sig Const} :
    B ∈ immediateConsequence P D I ↔
      ∃ r ∈ P, ∃ ν : Var → Const,
        (∀ v, r.HasVar v → ν v ∈ adom P D) ∧
        (∀ b ∈ r.body, BodyAtomSatisfied D I ν b) ∧
        r.head.eval ν = B := by rfl

theorem immediateConsequence_mono_right [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) : Monotone (immediateConsequence P D) := by
  intro I₁ I₂ hI B ⟨r, hr, ν, hdom, hbody, hhead⟩
  refine ⟨r, hr, ν, hdom, fun b hb => ?_, hhead⟩
  have hsat := hbody b hb
  cases b with
  | inl e => exact hsat
  | inr i => exact hI hsat

theorem immediateConsequence_mono_left [DecidableEq Const] (P : Program Sig Var Const)
    {D₁ D₂ : Database Sig Const} (hD : D₁ ⊆ D₂) (I : Set (IdbAtom Sig Const)) :
    immediateConsequence P D₁ I ⊆ immediateConsequence P D₂ I := by
  intro B ⟨r, hr, ν, hdom, hbody, hhead⟩
  refine ⟨r, hr, ν, fun v hv => adom_mono P hD (hdom v hv), fun b hb => ?_, hhead⟩
  have hsat := hbody b hb
  cases b with
  | inl e => exact hD hsat
  | inr i => exact hsat

theorem immediateConsequence_subset_active [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) (I : Set (IdbAtom Sig Const)) {B : IdbAtom Sig Const}
    (hB : B ∈ immediateConsequence P D I) : B.consts ⊆ adom P D := by
  obtain ⟨r, hr, ν, hdom, _, rfl⟩ := hB
  intro c hc
  obtain ⟨i, hi⟩ := Atom.mem_consts_iff.mp hc
  change Term.eval ν (r.head.args i) = c at hi
  cases ht : r.head.args i with
  | var v =>
    rw [ht, Term.eval_var] at hi
    rw [← hi]
    exact hdom v (r.safe v ⟨i, ht⟩)
  | const d =>
    rw [ht, Term.eval_const] at hi
    rw [← hi]
    exact rule_consts_subset_adom hr
      (r.head_termConsts_subset (Atom.mem_termConsts_iff.mpr ⟨i, ht⟩))

/-- For any `I` contained in the active intensional Herbrand base, every valuation satisfying a rule
body over `D ∪ I` automatically maps all rule variables into `adom(P, D)`. -/
theorem mem_immediateConsequence_of_active [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} {I : Set (IdbAtom Sig Const)}
    (hI : ∀ a ∈ I, a.consts ⊆ adom P D) {r : Rule Sig Var Const} (hr : r ∈ P)
    {ν : Var → Const} (hbody : ∀ b ∈ r.body, BodyAtomSatisfied D I ν b) :
    r.head.eval ν ∈ immediateConsequence P D I := by
  refine ⟨r, hr, ν, fun v ⟨b, hb, hvb⟩ => ?_, hbody, rfl⟩
  have hsat := hbody b hb
  cases b with
  | inl e =>
    exact dbAtom_consts_subset_adom P hsat (Atom.eval_var_mem_consts hvb)
  | inr i =>
    exact hI _ hsat (Atom.eval_var_mem_consts hvb)

/-- The immediate-consequence operator bundled as an `OrderHom` on `Set (IdbAtom Sig Const)`. -/
def immediateConsequenceHom [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) : Set (IdbAtom Sig Const) →o Set (IdbAtom Sig Const) where
  toFun := immediateConsequence P D
  monotone' := immediateConsequence_mono_right P D

/-- The Kleene iteration sequence `I₀ = ∅`, `I_{i+1} = I_i ∪ T_{P, D}(I_i)` (`main.tex:168-170`). -/
def kleeneSeq [DecidableEq Const] (P : Program Sig Var Const) (D : Database Sig Const) :
    ℕ → Set (IdbAtom Sig Const)
  | 0 => ∅
  | n + 1 => kleeneSeq P D n ∪ immediateConsequence P D (kleeneSeq P D n)

@[simp] theorem kleeneSeq_zero [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) : kleeneSeq P D 0 = ∅ := by rfl

@[simp] theorem kleeneSeq_succ [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) (n : ℕ) :
    kleeneSeq P D (n + 1) = kleeneSeq P D n ∪ immediateConsequence P D (kleeneSeq P D n) := by rfl

theorem kleeneSeq_mono_stage [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) : Monotone (kleeneSeq P D) := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact Set.subset_union_left

theorem kleeneSeq_mono_db [DecidableEq Const] (P : Program Sig Var Const)
    {D₁ D₂ : Database Sig Const} (hD : D₁ ⊆ D₂) (n : ℕ) :
    kleeneSeq P D₁ n ⊆ kleeneSeq P D₂ n := by
  induction n with
  | zero => exact Set.Subset.refl _
  | succ n ih =>
    refine Set.union_subset_union ih ?_
    exact (immediateConsequence_mono_left P hD _).trans (immediateConsequence_mono_right P D₂ ih)

theorem kleeneSeq_subset_active [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) (n : ℕ) {B : IdbAtom Sig Const} (hB : B ∈ kleeneSeq P D n) :
    B.consts ⊆ adom P D := by
  induction n with
  | zero => exact False.elim hB
  | succ n ih =>
    rcases hB with h | h
    · exact ih h
    · exact immediateConsequence_subset_active P D _ h

/-- Every atom in `kleeneSeq P D n` has head predicate appearing in `P` and constants in
`adom(P, D)`, hence lies in a fixed finite subset of `IdbAtom Sig Const`. -/
private theorem kleeneSeq_subset_finite_bound [DecidableEq Const]
    (P : Program Sig Var Const) (D : Database Sig Const) :
    ∃ S : Set (IdbAtom Sig Const), S.Finite ∧ ∀ n, kleeneSeq P D n ⊆ S := by
  classical
  let preds : Finset Sig.IDB := P.image fun r => r.head.pred
  let S : Finset (IdbAtom Sig Const) :=
    preds.biUnion fun p =>
      (Fintype.piFinset fun _ : Fin (Sig.idbArity p) => adom P D).image fun args => ⟨p, args⟩
  refine ⟨(S : Set (IdbAtom Sig Const)), S.finite_toSet, fun n => ?_⟩
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    refine Set.union_subset ih fun B hB => ?_
    have hact := immediateConsequence_subset_active P D _ hB
    obtain ⟨r, hr, ν, _, _, rfl⟩ := hB
    simp only [Finset.mem_coe, S, Finset.mem_biUnion, preds, Finset.mem_image,
      Fintype.mem_piFinset]
    refine ⟨r.head.pred, ⟨r, hr, rfl⟩, (r.head.eval ν).args, fun i => ?_, rfl⟩
    exact hact (Atom.mem_consts_iff.mpr ⟨i, rfl⟩)

/-- The Kleene sequence stabilizes after finitely many steps (`main.tex:169-170`). -/
theorem kleeneSeq_stabilizes [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) :
    ∃ N : ℕ, (∀ n ≥ N, kleeneSeq P D n = kleeneSeq P D N) ∧
      immediateConsequence P D (kleeneSeq P D N) ⊆ kleeneSeq P D N := by
  classical
  obtain ⟨S, hSfin, hSsub⟩ := kleeneSeq_subset_finite_bound P D
  have hfin : ∀ n, (kleeneSeq P D n).Finite := fun n => hSfin.subset (hSsub n)
  let cardAt (n : ℕ) : ℕ := (hfin n).toFinset.card
  have hcard_le : ∀ n, cardAt n ≤ hSfin.toFinset.card := fun n =>
    Finset.card_le_card fun x hx =>
      hSfin.mem_toFinset.mpr (hSsub n ((hfin n).mem_toFinset.mp hx))
  have hstep : ∀ n, kleeneSeq P D n ≠ kleeneSeq P D (n + 1) → cardAt n < cardAt (n + 1) := by
    intro n hne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      exact (hfin (n + 1)).mem_toFinset.mpr
        (kleeneSeq_mono_stage P D (Nat.le_succ n) ((hfin n).mem_toFinset.mp hx))
    · intro heq
      apply hne
      ext x
      have hx := Finset.ext_iff.mp heq x
      simpa only [Set.Finite.mem_toFinset] using hx
  have hex : ∃ N, kleeneSeq P D N = kleeneSeq P D (N + 1) := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ n, n ≤ cardAt n := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hlt := hstep n (hall n)
        omega
    have h1 := hgrow (hSfin.toFinset.card + 1)
    have h2 := hcard_le (hSfin.toFinset.card + 1)
    omega
  obtain ⟨N, hN⟩ := hex
  have hfix : immediateConsequence P D (kleeneSeq P D N) ⊆ kleeneSeq P D N := by
    intro B hB
    have hmem : B ∈ kleeneSeq P D (N + 1) := Or.inr hB
    rwa [← hN] at hmem
  have hconst : ∀ k, kleeneSeq P D (N + k) = kleeneSeq P D N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ, kleeneSeq_succ, ih]
      exact Set.union_eq_left.mpr hfix
  refine ⟨N, fun n hn => ?_, hfix⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hconst k

/-- The least fixpoint of `T_{P, D}`, defined as the union of the Kleene sequence
(`main.tex:168-172`). -/
def leastFixpoint [DecidableEq Const] (P : Program Sig Var Const) (D : Database Sig Const) :
    Set (IdbAtom Sig Const) :=
  ⋃ n, kleeneSeq P D n

theorem mem_leastFixpoint_iff [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} {B : IdbAtom Sig Const} :
    B ∈ leastFixpoint P D ↔ ∃ n, B ∈ kleeneSeq P D n :=
  Set.mem_iUnion

theorem kleeneSeq_subset_leastFixpoint [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) (n : ℕ) : kleeneSeq P D n ⊆ leastFixpoint P D :=
  Set.subset_iUnion _ n

theorem leastFixpoint_eq_kleeneSeq_of_stabilizes [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) {N : ℕ} (hN : ∀ n ≥ N, kleeneSeq P D n = kleeneSeq P D N) :
    leastFixpoint P D = kleeneSeq P D N := by
  ext B
  rw [mem_leastFixpoint_iff]
  constructor
  · rintro ⟨n, hn⟩
    rcases le_total n N with hle | hge
    · exact kleeneSeq_mono_stage P D hle hn
    · rwa [hN n hge] at hn
  · intro hB
    exact ⟨N, hB⟩

theorem leastFixpoint_mono_db [DecidableEq Const] (P : Program Sig Var Const)
    {D₁ D₂ : Database Sig Const} (hD : D₁ ⊆ D₂) :
    leastFixpoint P D₁ ⊆ leastFixpoint P D₂ := by
  intro B hB
  obtain ⟨n, hn⟩ := mem_leastFixpoint_iff.mp hB
  exact mem_leastFixpoint_iff.mpr ⟨n, kleeneSeq_mono_db P hD n hn⟩

theorem leastFixpoint_subset_active [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) {B : IdbAtom Sig Const} (hB : B ∈ leastFixpoint P D) :
    B.consts ⊆ adom P D := by
  obtain ⟨n, hn⟩ := mem_leastFixpoint_iff.mp hB
  exact kleeneSeq_subset_active P D n hn

/-- `leastFixpoint P D` is closed under one application of `T_{P, D}`. -/
theorem immediateConsequence_leastFixpoint_subset [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) :
    immediateConsequence P D (leastFixpoint P D) ⊆ leastFixpoint P D := by
  obtain ⟨N, hN, hfix⟩ := kleeneSeq_stabilizes P D
  rw [leastFixpoint_eq_kleeneSeq_of_stabilizes P D hN]
  exact hfix

/-- `leastFixpoint P D` is the exact least fixpoint (`OrderHom.lfp`) of `T_{P, D}`. -/
theorem leastFixpoint_eq_lfp [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) :
    leastFixpoint P D = OrderHom.lfp (immediateConsequenceHom P D) := by
  apply Set.Subset.antisymm
  · intro B hB
    obtain ⟨n, hn⟩ := mem_leastFixpoint_iff.mp hB
    clear hB
    induction n generalizing B with
    | zero => exact False.elim hn
    | succ n ih =>
      rcases hn with h | h
      · exact ih h
      · have hsub : kleeneSeq P D n ⊆ OrderHom.lfp (immediateConsequenceHom P D) :=
          fun _ hx => ih hx
        have hfix : immediateConsequence P D (OrderHom.lfp (immediateConsequenceHom P D)) =
            OrderHom.lfp (immediateConsequenceHom P D) :=
          OrderHom.map_lfp (immediateConsequenceHom P D)
        rw [← hfix]
        exact immediateConsequence_mono_right P D hsub h
  · exact OrderHom.lfp_le (immediateConsequenceHom P D)
      (immediateConsequence_leastFixpoint_subset P D)

/-- Positive Datalog entailment `P ∪ D ⊨ A` (`main.tex:170-174`):
`A` is an extensional fact in `D`, or an intensional fact in the least fixpoint of `T_{P, D}`. -/
def Entails [DecidableEq Const] (P : Program Sig Var Const) (D : Database Sig Const) :
    GroundAtom Sig Const → Prop
  | .inl e => e ∈ D
  | .inr i => i ∈ leastFixpoint P D

@[simp] theorem entails_inl_iff [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) (e : EdbAtom Sig Const) :
    Entails P D (.inl e) ↔ e ∈ D := by rfl

@[simp] theorem entails_inr_iff [DecidableEq Const] (P : Program Sig Var Const)
    (D : Database Sig Const) (i : IdbAtom Sig Const) :
    Entails P D (.inr i) ↔ i ∈ leastFixpoint P D := by rfl

/-- Positive Datalog entailment is monotone in the extensional database. -/
theorem entails_mono [DecidableEq Const] (P : Program Sig Var Const)
    {D₁ D₂ : Database Sig Const} (hD : D₁ ⊆ D₂) {A : GroundAtom Sig Const}
    (hA : Entails P D₁ A) : Entails P D₂ A := by
  cases A with
  | inl e => exact hD hA
  | inr i => exact leastFixpoint_mono_db P hD hA

/-- Any entailed ground atom has all its constants in `adom(P, D)` (`main.tex:172-174`). -/
theorem consts_subset_adom_of_entails [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} {A : GroundAtom Sig Const} (hA : Entails P D A) :
    groundAtomConsts A ⊆ adom P D := by
  cases A with
  | inl e => exact dbAtom_consts_subset_adom P hA
  | inr i => exact leastFixpoint_subset_active P D hA

/-- Soundness of applying a rule of `P` whose body atoms are all entailed. -/
theorem entails_of_rule [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} {r : Rule Sig Var Const} (hr : r ∈ P) {ν : Var → Const}
    (hbody : ∀ b ∈ r.body, Entails P D (evalTermAtom ν b)) :
    Entails P D (.inr (r.head.eval ν)) := by
  apply immediateConsequence_leastFixpoint_subset P D
  refine mem_immediateConsequence_of_active
    (fun a ha => leastFixpoint_subset_active P D ha) hr fun b hb => ?_
  have hsat := hbody b hb
  cases b with
  | inl e => exact hsat
  | inr i => exact hsat

/-- Ordinary finite proof-tree unfoldings for positive Datalog (`main.tex:520-522, 942-943`):
leaves are extensional facts in `D`, internal nodes are intensional atoms justified by an
active-domain ground rule instance of `P`, and repeated atoms/rules are not quotiented. -/
inductive ProofTree [DecidableEq Const] (P : Program Sig Var Const) (D : Database Sig Const) :
    GroundAtom Sig Const → Type (max u v w t) where
  /-- Extensional leaf justified by membership in `D`. -/
  | leaf (e : EdbAtom Sig Const) (he : e ∈ D) : ProofTree P D (.inl e)
  /-- Intensional node justified by a ground instance `(r, ν)` of `r ∈ P`. -/
  | node (r : Rule Sig Var Const) (hr : r ∈ P) (ν : Var → Const)
      (hdom : ∀ v, r.HasVar v → ν v ∈ adom P D)
      (children : ∀ i : Fin r.body.length,
        ProofTree P D (evalTermAtom ν (r.body.get i))) :
      ProofTree P D (.inr (r.head.eval ν))

namespace ProofTree

/-- Depth (height) of a finite proof tree: `0` for leaves and `1 + max child depth` for rule
nodes. -/
def depth [DecidableEq Const] {P : Program Sig Var Const} {D : Database Sig Const} :
    ∀ {A : GroundAtom Sig Const}, ProofTree P D A → ℕ
  | _, .leaf _ _ => 0
  | _, .node r _ _ _ children =>
    1 + Finset.univ.sup fun i : Fin r.body.length => depth (children i)

theorem depth_leaf [DecidableEq Const] {P : Program Sig Var Const} {D : Database Sig Const}
    (e : EdbAtom Sig Const) (he : e ∈ D) :
    (ProofTree.leaf (P := P) e he).depth = 0 := by rfl

theorem depth_node [DecidableEq Const] {P : Program Sig Var Const} {D : Database Sig Const}
    (r : Rule Sig Var Const) (hr : r ∈ P) (ν : Var → Const)
    (hdom : ∀ v, r.HasVar v → ν v ∈ adom P D)
    (children : ∀ i : Fin r.body.length, ProofTree P D (evalTermAtom ν (r.body.get i))) :
    (ProofTree.node r hr ν hdom children).depth =
      1 + Finset.univ.sup fun i : Fin r.body.length => (children i).depth := by rfl

/-- Every finite proof tree derives an entailed ground atom. -/
theorem entails [DecidableEq Const] {P : Program Sig Var Const} {D : Database Sig Const}
    {A : GroundAtom Sig Const} (T : ProofTree P D A) : Entails P D A := by
  induction T with
  | leaf e he => exact he
  | node r hr ν _ _ ih =>
    refine entails_of_rule hr fun b hb => ?_
    obtain ⟨i, rfl⟩ := List.get_of_mem hb
    exact ih i

end ProofTree

/-- Every atom appearing at Kleene stage `n` has a finite proof tree. -/
theorem nonempty_proofTree_of_kleeneSeq [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} :
    ∀ n {B : IdbAtom Sig Const}, B ∈ kleeneSeq P D n → Nonempty (ProofTree P D (.inr B))
  | 0, _, h => False.elim h
  | n + 1, B, h => by
    rcases h with hprev | ⟨r, hr, ν, hdom, hbody, rfl⟩
    · exact nonempty_proofTree_of_kleeneSeq n hprev
    · have hchild : ∀ i : Fin r.body.length,
          Nonempty (ProofTree P D (evalTermAtom ν (r.body.get i))) := by
        intro i
        have hbi := hbody (r.body.get i) (List.get_mem _ _)
        cases hget : r.body.get i with
        | inl e =>
          rw [hget] at hbi
          exact ⟨.leaf (e.eval ν) hbi⟩
        | inr a =>
          rw [hget] at hbi
          exact nonempty_proofTree_of_kleeneSeq n hbi
      exact ⟨.node r hr ν hdom fun i => Classical.choice (hchild i)⟩

/-- Soundness and completeness of finite proof trees for positive Datalog entailment. -/
theorem nonempty_proofTree_iff_entails [DecidableEq Const] {P : Program Sig Var Const}
    {D : Database Sig Const} {A : GroundAtom Sig Const} :
    Nonempty (ProofTree P D A) ↔ Entails P D A := by
  constructor
  · rintro ⟨T⟩
    exact T.entails
  · intro hA
    cases A with
    | inl e => exact ⟨.leaf e hA⟩
    | inr i =>
      obtain ⟨n, hn⟩ := mem_leastFixpoint_iff.mp hA
      exact nonempty_proofTree_of_kleeneSeq n hn

/-- One-step dependency relation between intensional predicates of `P`:
`idbDepRel P p q` holds when some rule of `P` has head predicate `q` and body predicate `p`. -/
def idbDepRel (P : Program Sig Var Const) (p q : Sig.IDB) : Prop :=
  ∃ r ∈ P, r.head.pred = q ∧ ∃ b ∈ r.body, ∃ i : IdbTermAtom Sig Var Const, b = .inr i ∧ i.pred = p

theorem idbDepRel_iff {P : Program Sig Var Const} {p q : Sig.IDB} :
    idbDepRel P p q ↔
      ∃ r ∈ P, r.head.pred = q ∧ ∃ b ∈ r.body,
        ∃ i : IdbTermAtom Sig Var Const, b = .inr i ∧ i.pred = p := by rfl

/-- A positive Datalog program `P` is nonrecursive if its intensional predicate dependency graph
is acyclic (`main.tex:625-628`). -/
def IsNonrecursive (P : Program Sig Var Const) : Prop :=
  ∀ p : Sig.IDB, ¬ Relation.TransGen (idbDepRel P) p p

theorem isNonrecursive_iff {P : Program Sig Var Const} :
    IsNonrecursive P ↔ ∀ p : Sig.IDB, ¬ Relation.TransGen (idbDepRel P) p p := by rfl

/-- Any program whose rule bodies contain only extensional atoms is nonrecursive. -/
theorem isNonrecursive_of_forall_body_edb {P : Program Sig Var Const}
    (h : ∀ r ∈ P, ∀ b ∈ r.body, b.isLeft) : IsNonrecursive P := by
  intro p hp
  cases hp with
  | single hstep =>
    obtain ⟨r, hr, _, b, hb, i, rfl, _⟩ := hstep
    exact Bool.noConfusion (h r hr (.inr i) hb)
  | tail _ hstep =>
    obtain ⟨r, hr, _, b, hb, i, rfl, _⟩ := hstep
    exact Bool.noConfusion (h r hr (.inr i) hb)

end AtomsAndRules

end Papers.arxiv_2607_16443
