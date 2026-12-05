module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tate Rowney, Riyaz Ahuja, Jeremy Avigad,
   Sean Welleck, "DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and
   External DSLs", arXiv:2602.18657, https://arxiv.org/abs/2602.18657. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.HasFresh
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Context
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LcAt
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.MultiApp
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.MultiSubst
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Logic.Relation

import Cslib.Foundations.Relation.Confluence
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Properties

/-!
# DSLean Core Definitions and Translation Carriers

This module defines the formal semantics of the DSLean bidirectional translation framework
described in Sections 2 and 4 of Tate Rowney, Riyaz Ahuja, Jeremy Avigad, and Sean Welleck,
*"DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and External DSLs"*
(`arXiv:2602.18657`, `main.tex`).

All carriers are built directly on upstream `Cslib` locally nameless λ-calculus and simply typed
λ-calculus (`Term`, `Term.LC`, `Term.FullBeta`, `Term.multiSubst`, `Term.multiApp`, `Stlc.Ty`,
`Stlc.Typing`, `Context`) and `Mathlib` context-free grammars (`Symbol`, `ContextFreeRule`,
`ContextFreeGrammar`).

## Main definitions

* `DefEq`: β-definitional equality on locally nameless terms (`Relation.EqvGen FullBeta`).
* `multiAbs`: iterated λ-abstraction `(λ x₁. ⋯ λ xₙ. body)` used in binder-dependence wrapping
  (`main.tex:274`).
* `RuleDirection`, `EquivRule`: DSLean translation equivalence rules (`<==>`, `==>`, `<==`,
  `main.tex:172, 232, 269, 443`) and their single-category CFG projection `toCFG` (`main.tex:288`).
* `SyntaxTree`: concrete syntax trees with bottom-up serialization `SyntaxTree.serialize`
  (`main.tex:272`), metavariable-substitution elaboration `SyntaxTree.elaborate` (`main.tex:302`),
  and well-formedness `SyntaxTree.WellFormed`.
* `ToExternalDeriv`: Lean-to-external translation derivations via definitional equality matching
  (`main.tex:271-272`).
* `TypedSyntaxTree`: extrinsically typed syntax-tree elaboration derivations over `Stlc.Typing`
  (`main.tex:257, 302`).
-/

public section

namespace Papers.arxiv_2602_18657

open Cslib
open Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Context
open scoped Cslib.LambdaCalculus.LocallyNameless.Stlc

section DefEqSection

variable {Var : Type*}

/-- Definitional equality modulo full β-conversion on locally nameless λ-terms, modeled as the
equivalence closure of `Cslib`'s full β-reduction `Term.FullBeta`. -/
@[expose]
def DefEq (M N : Term Var) : Prop :=
  Relation.EqvGen (fun a b : Term Var ↦ a ⭢βᶠ b) M N

/-- Reflexivity of `DefEq`. -/
@[refl]
theorem defEq_refl (M : Term Var) : DefEq M M :=
  Relation.EqvGen.refl M

/-- Symmetry of `DefEq`. -/
@[symm]
theorem defEq_symm {M N : Term Var} (h : DefEq M N) : DefEq N M :=
  Relation.EqvGen.symm M N h

/-- Transitivity of `DefEq`. -/
@[trans]
theorem defEq_trans {L M N : Term Var} (h₁ : DefEq L M) (h₂ : DefEq M N) : DefEq L N :=
  Relation.EqvGen.trans L M N h₁ h₂

/-- A single full β-reduction step implies definitional equality. -/
theorem defEq_of_fullBeta {M N : Term Var} (h : M ⭢βᶠ N) : DefEq M N :=
  Relation.EqvGen.rel M N h

/-- Multi-step full β-reduction implies definitional equality. -/
theorem defEq_of_reflTransGen {M N : Term Var} (h : M ↠βᶠ N) : DefEq M N := by
  induction h with
  | refl => exact defEq_refl _
  | tail _ hstep ih => exact defEq_trans ih (defEq_of_fullBeta hstep)

/-- `DefEq` is an equivalence relation on `Term Var`. -/
theorem defEq_equivalence : Equivalence (@DefEq Var) :=
  ⟨defEq_refl, @defEq_symm Var, @defEq_trans Var⟩

/-- Church–Rosser characterization of `DefEq`: two terms are definitionally equal iff they have a
common full β-reduct. -/
theorem defEq_iff_join [HasFresh Var] {M N : Term Var} :
    DefEq M N ↔ Relation.Join (fun a b : Term Var ↦ a ↠βᶠ b) M N := by
  classical
  constructor
  · intro h
    have hcr : Relation.ChurchRosser (fun a b : Term Var ↦ a ⭢βᶠ b) :=
      Relation.confluent_iff_churchRosser.mp confluent_fullBeta
    exact Relation.churchRosser_iff_eqvGen_le_join_reflTransGen.mp hcr M N h
  · rintro ⟨w, hMw, hNw⟩
    exact defEq_trans (defEq_of_reflTransGen hMw) (defEq_symm (defEq_of_reflTransGen hNw))

/-- Distinct β-normal terms are never definitionally equal. -/
theorem defEq_normal_eq [HasFresh Var] {M N : Term Var}
    (hM : Relation.Normal (fun a b : Term Var ↦ a ⭢βᶠ b) M)
    (hN : Relation.Normal (fun a b : Term Var ↦ a ⭢βᶠ b) N) (h : DefEq M N) : M = N := by
  classical
  have hcr : Relation.ChurchRosser (fun a b : Term Var ↦ a ⭢βᶠ b) :=
    Relation.confluent_iff_churchRosser.mp confluent_fullBeta
  exact hcr.normal_eq hM hN h

/-- Left congruence of `DefEq` under application when the argument is locally closed. -/
theorem defEq_app_left {M M' N : Term Var} (h : DefEq M M') (hN : N.LC) :
    DefEq (Term.app M N) (Term.app M' N) := by
  induction h with
  | rel _ _ hstep =>
    exact defEq_of_reflTransGen (FullBeta.redex_app_l_cong (.single hstep) hN)
  | refl _ => exact defEq_refl _
  | symm _ _ _ ih => exact defEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact defEq_trans ih₁ ih₂

/-- Right congruence of `DefEq` under application when the function is locally closed. -/
theorem defEq_app_right {M N N' : Term Var} (hM : M.LC) (h : DefEq N N') :
    DefEq (Term.app M N) (Term.app M N') := by
  induction h with
  | rel _ _ hstep =>
    exact defEq_of_reflTransGen (FullBeta.redex_app_r_cong (.single hstep) hM)
  | refl _ => exact defEq_refl _
  | symm _ _ _ ih => exact defEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact defEq_trans ih₁ ih₂

/-- Left congruence of `DefEq` under variable substitution for a locally closed substitute. -/
theorem defEq_subst_left [DecidableEq Var] [HasFresh Var] {M M' s : Term Var} {x : Var}
    (h : DefEq M M') (hs : s.LC) : DefEq (M[x := s]) (M'[x := s]) := by
  induction h with
  | rel _ _ hstep => exact defEq_of_fullBeta (FullBeta.redex_subst_cong_lc _ _ s x hstep hs)
  | refl _ => exact defEq_refl _
  | symm _ _ _ ih => exact defEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact defEq_trans ih₁ ih₂

/-- Right congruence of `DefEq` under variable substitution into a locally closed host term. -/
theorem defEq_subst_right [DecidableEq Var] [HasFresh Var] {M s s' : Term Var} {x : Var}
    (hM : M.LC) (h : DefEq s s') : DefEq (M[x := s]) (M[x := s']) := by
  induction h with
  | rel _ _ hstep => exact defEq_of_reflTransGen (FullBeta.step_subst_cong_r M _ _ hstep hM)
  | refl _ => exact defEq_refl _
  | symm _ _ _ ih => exact defEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact defEq_trans ih₁ ih₂

/-- Full congruence of `DefEq` under variable substitution on locally closed terms. -/
theorem defEq_subst_congr [DecidableEq Var] [HasFresh Var] {M M' s s' : Term Var} {x : Var}
    (hM' : M'.LC) (hs : s.LC) (hM : DefEq M M') (hs_eq : DefEq s s') :
    DefEq (M[x := s]) (M'[x := s']) :=
  defEq_trans (defEq_subst_left hM hs) (defEq_subst_right hM' hs_eq)

/-- Multi-substitution preserves local closure whenever the host term and environment are
locally closed. -/
theorem multiSubst_lc [DecidableEq Var] [HasFresh Var] {E : Term.Env Var} {M : Term Var}
    (hM : M.LC) (hE : Term.envLC E) : (Term.multiSubst E M).LC := by
  induction E with
  | nil => exact hM
  | cons p E' ih =>
    rcases p with ⟨x, s⟩
    have hs : s.LC := hE List.mem_cons_self
    have hE' : Term.envLC E' := fun hmem ↦ hE (List.mem_cons_of_mem _ hmem)
    exact Term.subst_lc (ih hE') hs

/-- Congruence of `DefEq` under `Term.multiSubst` for environments with matching keys and
definitionally equal locally closed entries. -/
theorem defEq_multiSubst_congr [DecidableEq Var] [HasFresh Var]
    {E₁ E₂ : Term.Env Var} {M₁ M₂ : Term Var}
    (hM₂ : M₂.LC) (hE₁ : Term.envLC E₁) (hE₂ : Term.envLC E₂)
    (hM : DefEq M₁ M₂)
    (hE : List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ DefEq p.2 q.2) E₁ E₂) :
    DefEq (Term.multiSubst E₁ M₁) (Term.multiSubst E₂ M₂) := by
  induction hE with
  | nil => exact hM
  | @cons p₁ p₂ E₁' E₂' hp hrest ih =>
    rcases p₁ with ⟨x₁, s₁⟩
    rcases p₂ with ⟨x₂, s₂⟩
    rcases hp with ⟨hx, hs_eq⟩
    dsimp only at hx hs_eq
    subst hx
    have hs₁ : s₁.LC := hE₁ List.mem_cons_self
    have hE₁' : Term.envLC E₁' := fun hm ↦ hE₁ (List.mem_cons_of_mem _ hm)
    have hE₂' : Term.envLC E₂' := fun hm ↦ hE₂ (List.mem_cons_of_mem _ hm)
    have hM₂' : (Term.multiSubst E₂' M₂).LC := multiSubst_lc hM₂ hE₂'
    have hsub := ih hE₁' hE₂'
    exact defEq_subst_congr hM₂' hs₁ hsub hs_eq

/-- Iterated λ-abstraction `λ x₁. ⋯ λ xₙ. body` in locally nameless syntax, modeling DSLean's
binder-dependence wrapper `(λ x₁. ⋯ λ xₙ. ?m)` (`main.tex:274`). -/
@[expose]
def multiAbs [DecidableEq Var] (xs : List Var) (body : Term Var) : Term Var :=
  xs.foldr (fun x acc ↦ (acc ^* x).abs) body

/-- `multiAbs` over the empty binder list returns `body`. -/
@[simp]
theorem multiAbs_nil [DecidableEq Var] (body : Term Var) : multiAbs [] body = body := rfl

/-- `multiAbs` on `x :: xs` closes `x` in `multiAbs xs body` and wraps in `Term.abs`. -/
@[simp]
theorem multiAbs_cons [DecidableEq Var] (x : Var) (xs : List Var) (body : Term Var) :
    multiAbs (x :: xs) body = ((multiAbs xs body) ^* x).abs := rfl

end DefEqSection

section RulesAndSyntax

/-- Translation direction of a DSLean equivalence rule (`<==>`, `==>`, `<==`,
`main.tex:172, 232, 443`). -/
inductive RuleDirection where
  /-- Bidirectional equivalence (`<==>`). -/
  | bidirectional
  /-- External-to-Lean only (`==>`). -/
  | fromExternalOnly
  /-- Lean-to-external only (`<==`). -/
  | toExternalOnly
  deriving DecidableEq, Repr

/-- Whether a rule direction permits translating from Lean to external syntax (`<==>` or `<==`). -/
@[expose]
def RuleDirection.allowsToExternal : RuleDirection → Bool
  | .bidirectional => true
  | .fromExternalOnly => false
  | .toExternalOnly => true

/-- Whether a rule direction permits translating from external syntax to Lean (`<==>` or `==>`). -/
@[expose]
def RuleDirection.allowsFromExternal : RuleDirection → Bool
  | .bidirectional => true
  | .fromExternalOnly => true
  | .toExternalOnly => false

/-- `allowsToExternal` on `bidirectional`. -/
@[simp]
theorem RuleDirection.allowsToExternal_bidirectional :
    RuleDirection.bidirectional.allowsToExternal = true := rfl

/-- `allowsToExternal` on `fromExternalOnly`. -/
@[simp]
theorem RuleDirection.allowsToExternal_fromExternalOnly :
    RuleDirection.fromExternalOnly.allowsToExternal = false := rfl

/-- `allowsToExternal` on `toExternalOnly`. -/
@[simp]
theorem RuleDirection.allowsToExternal_toExternalOnly :
    RuleDirection.toExternalOnly.allowsToExternal = true := rfl

/-- `allowsFromExternal` on `bidirectional`. -/
@[simp]
theorem RuleDirection.allowsFromExternal_bidirectional :
    RuleDirection.bidirectional.allowsFromExternal = true := rfl

/-- `allowsFromExternal` on `fromExternalOnly`. -/
@[simp]
theorem RuleDirection.allowsFromExternal_fromExternalOnly :
    RuleDirection.fromExternalOnly.allowsFromExternal = true := rfl

/-- `allowsFromExternal` on `toExternalOnly`. -/
@[simp]
theorem RuleDirection.allowsFromExternal_toExternalOnly :
    RuleDirection.toExternalOnly.allowsFromExternal = false := rfl

/-- A DSLean equivalence rule pairing an external syntax pattern of terminals (`Tok`) and
nonterminals (`Var`) with a partially elaborated Lean expression pattern (`Term Var`) and a
direction (`main.tex:269`). -/
@[ext]
structure EquivRule (Tok Var : Type*) where
  /-- External syntax pattern: sequence of terminal tokens and nonterminal placeholders. -/
  extPattern : List (Symbol Tok Var)
  /-- Partially elaborated Lean pattern whose free variables include nonterminal metavariables. -/
  leanPattern : Term Var
  /-- Permitted translation direction (`<==>`, `==>`, or `<==`). -/
  direction : RuleDirection

/-- Finite set of nonterminal variables occurring in a rule's external syntax pattern. -/
def EquivRule.extNonterminals {Tok Var : Type*} [DecidableEq Var]
    (r : EquivRule Tok Var) : Finset Var :=
  (r.extPattern.filterMap fun s ↦
    match s with
    | .terminal _ => none
    | .nonterminal v => some v).toFinset

/-- Characterization of membership in `EquivRule.extNonterminals`. -/
theorem EquivRule.mem_extNonterminals {Tok Var : Type*} [DecidableEq Var]
    {r : EquivRule Tok Var} {v : Var} :
    v ∈ r.extNonterminals ↔ Symbol.nonterminal v ∈ r.extPattern := by
  simp only [EquivRule.extNonterminals, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hsome⟩
    cases s with
    | terminal t => simp at hsome
    | nonterminal w =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact hs
  · intro hv
    exact ⟨Symbol.nonterminal v, hv, rfl⟩

/-- Relative to ambient constant names `ambientConsts`, a rule is balanced (reversible in variable
coverage) iff its external nonterminals match the metavariables appearing in its Lean pattern
(`main.tex:227, 269`). -/
def EquivRule.IsBalanced {Tok Var : Type*} [DecidableEq Var]
    (ambientConsts : Finset Var) (r : EquivRule Tok Var) : Prop :=
  r.extNonterminals = r.leanPattern.fv \ ambientConsts

/-- Characterization of `EquivRule.IsBalanced`. -/
theorem EquivRule.isBalanced_iff {Tok Var : Type*} [DecidableEq Var]
    {ambientConsts : Finset Var} {r : EquivRule Tok Var} :
    r.IsBalanced ambientConsts ↔ r.extNonterminals = r.leanPattern.fv \ ambientConsts :=
  Iff.rfl

/-- Collapse every nonterminal symbol to the single syntax category `Unit` (`main.tex:288`). -/
@[expose]
def collapseSymbol {Tok Var : Type*} : Symbol Tok Var → Symbol Tok Unit
  | .terminal tok => .terminal tok
  | .nonterminal _ => .nonterminal ()

/-- `collapseSymbol` preserves terminals. -/
@[simp]
theorem collapseSymbol_terminal {Tok Var : Type*} (tok : Tok) :
    collapseSymbol (Var := Var) (.terminal tok) = .terminal tok := rfl

/-- `collapseSymbol` maps every nonterminal to `()`. -/
@[simp]
theorem collapseSymbol_nonterminal {Tok Var : Type*} (v : Var) :
    collapseSymbol (Tok := Tok) (.nonterminal v) = .nonterminal () := rfl

/-- Production rule of the single-category context-free grammar associated with an `EquivRule`
(`main.tex:288`). -/
@[expose, simps]
def EquivRule.toCFGRule {Tok Var : Type*} (r : EquivRule Tok Var) :
    ContextFreeRule Tok Unit where
  input := ()
  output := r.extPattern.map collapseSymbol

/-- Single-category `Mathlib` `ContextFreeGrammar` induced by a finite list of DSLean equivalence
rules (`main.tex:288`: *"A single syntax category is used for each DSL"*). -/
@[expose, simps]
def toCFG {Tok Var : Type*} [DecidableEq Tok] (rules : List (EquivRule Tok Var)) :
    ContextFreeGrammar Tok where
  NT := Unit
  initial := ()
  rules := (rules.map EquivRule.toCFGRule).toFinset

/-- Concrete Syntax Tree (CST) representing a parse/translation derivation built from DSLean
equivalence rules (`main.tex:272, 301`). -/
inductive SyntaxTree (Tok Var : Type*) where
  /-- Apply an equivalence rule with named child subtrees for its nonterminal placeholders. -/
  | node (rule : EquivRule Tok Var) (children : List (Var × SyntaxTree Tok Var))

/-- Look up the child subtree associated with nonterminal `v` in an association list. -/
def lookupChild {Tok Var : Type*} [DecidableEq Var] (v : Var) :
    List (Var × SyntaxTree Tok Var) → Option (SyntaxTree Tok Var)
  | [] => none
  | (w, t) :: rest => if v = w then some t else lookupChild v rest

/-- Looking up in an empty child list returns `none`. -/
@[simp]
theorem lookupChild_nil {Tok Var : Type*} [DecidableEq Var] (v : Var) :
    lookupChild (Tok := Tok) v [] = none := by
  rfl

/-- Looking up at the head compares keys. -/
@[simp]
theorem lookupChild_cons {Tok Var : Type*} [DecidableEq Var] (v w : Var)
    (t : SyntaxTree Tok Var) (rest : List (Var × SyntaxTree Tok Var)) :
    lookupChild v ((w, t) :: rest) = if v = w then some t else lookupChild v rest := by
  rfl

/-- If `lookupChild v children = some t`, then `(v, t) ∈ children`. -/
theorem mem_of_lookupChild_eq_some {Tok Var : Type*} [DecidableEq Var]
    {v : Var} {children : List (Var × SyntaxTree Tok Var)} {t : SyntaxTree Tok Var}
    (h : lookupChild v children = some t) : (v, t) ∈ children := by
  induction children with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨w, u⟩
    simp only [lookupChild_cons] at h
    split at h
    · rename_i hvw
      subst hvw
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- If `children` has distinct keys and `(v, t) ∈ children`, then
`lookupChild v children = some t`. -/
theorem lookupChild_eq_some_of_mem {Tok Var : Type*} [DecidableEq Var]
    {v : Var} {children : List (Var × SyntaxTree Tok Var)} {t : SyntaxTree Tok Var}
    (hnodup : (children.map Prod.fst).Nodup) (hmem : (v, t) ∈ children) :
    lookupChild v children = some t := by
  induction children with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨w, u⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists] at hnodup
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp
    · have hne : v ≠ w := by
        rintro rfl
        exact hnodup.1 t htail
      simp [hne, ih hnodup.2 htail]

/-- Serialize a pattern using a pre-serialized child table (`main.tex:272`). -/
def serializePattern {Tok Var : Type*} [DecidableEq Var]
    (serChildren : List (Var × List Tok)) : List (Symbol Tok Var) → List Tok
  | [] => []
  | .terminal tok :: rest => tok :: serializePattern serChildren rest
  | .nonterminal v :: rest =>
      let part :=
        match serChildren.find? (fun p ↦ p.1 = v) with
        | some (_, toks) => toks
        | none => []
      part ++ serializePattern serChildren rest

/-- `serializePattern` on the empty pattern is `[]`. -/
@[simp]
theorem serializePattern_nil {Tok Var : Type*} [DecidableEq Var]
    (serChildren : List (Var × List Tok)) :
    serializePattern serChildren [] = [] := by
  rfl

/-- `serializePattern` prepends terminal tokens. -/
@[simp]
theorem serializePattern_cons_terminal {Tok Var : Type*} [DecidableEq Var]
    (serChildren : List (Var × List Tok)) (tok : Tok) (rest : List (Symbol Tok Var)) :
    serializePattern serChildren (.terminal tok :: rest) =
      tok :: serializePattern serChildren rest := by
  rfl

/-- `serializePattern` expands a nonterminal by looking up its serialized child tokens. -/
@[simp]
theorem serializePattern_cons_nonterminal {Tok Var : Type*} [DecidableEq Var]
    (serChildren : List (Var × List Tok)) (v : Var) (rest : List (Symbol Tok Var)) :
    serializePattern serChildren (.nonterminal v :: rest) =
      (match serChildren.find? (fun p ↦ p.1 = v) with
        | some (_, toks) => toks
        | none => []) ++ serializePattern serChildren rest := by
  rfl

/-- Bottom-up serialization of a `SyntaxTree` to a list of external tokens (`main.tex:272`). -/
def SyntaxTree.serialize {Tok Var : Type*} [DecidableEq Var] :
    SyntaxTree Tok Var → List Tok
  | .node r children =>
      serializePattern
        (children.attach.map fun ⟨⟨v, t⟩, _hmem⟩ ↦ (v, t.serialize))
        r.extPattern
termination_by st => sizeOf st
decreasing_by
  have hlt := List.sizeOf_lt_of_mem _hmem
  simp only [SyntaxTree.node.sizeOf_spec, Prod.mk.sizeOf_spec] at hlt ⊢
  omega

/-- Serialization of a list of named child subtrees. -/
def SyntaxTree.serializeChildren {Tok Var : Type*} [DecidableEq Var]
    (children : List (Var × SyntaxTree Tok Var)) : List (Var × List Tok) :=
  children.map fun p ↦ (p.1, p.2.serialize)

/-- Unfolding equation for `SyntaxTree.serialize` on a node. -/
@[simp]
theorem SyntaxTree.serialize_node {Tok Var : Type*} [DecidableEq Var]
    (r : EquivRule Tok Var) (children : List (Var × SyntaxTree Tok Var)) :
    (SyntaxTree.node r children).serialize =
      serializePattern (SyntaxTree.serializeChildren children) r.extPattern := by
  rw [SyntaxTree.serialize]
  unfold SyntaxTree.serializeChildren
  congr 1
  induction children with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, t⟩
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (List.cons _) ih

/-- `SyntaxTree.serializeChildren` on `[]`. -/
@[simp]
theorem SyntaxTree.serializeChildren_nil {Tok Var : Type*} [DecidableEq Var] :
    SyntaxTree.serializeChildren (Tok := Tok) (Var := Var) [] = [] := by
  rfl

/-- `SyntaxTree.serializeChildren` on `(v, t) :: rest`. -/
@[simp]
theorem SyntaxTree.serializeChildren_cons {Tok Var : Type*} [DecidableEq Var]
    (v : Var) (t : SyntaxTree Tok Var) (rest : List (Var × SyntaxTree Tok Var)) :
    SyntaxTree.serializeChildren ((v, t) :: rest) =
      (v, t.serialize) :: SyntaxTree.serializeChildren rest := by
  rfl

/-- Bottom-up elaboration of a `SyntaxTree` into a locally nameless Lean term by substituting
elaborated children into `rule.leanPattern` (`main.tex:302`). -/
def SyntaxTree.elaborate {Tok Var : Type*} [DecidableEq Var] :
    SyntaxTree Tok Var → Term Var
  | .node r children =>
      Term.multiSubst
        (children.attach.map fun ⟨⟨v, t⟩, _hmem⟩ ↦ ⟨v, t.elaborate⟩)
        r.leanPattern
termination_by st => sizeOf st
decreasing_by
  have hlt := List.sizeOf_lt_of_mem _hmem
  simp only [SyntaxTree.node.sizeOf_spec, Prod.mk.sizeOf_spec] at hlt ⊢
  omega

/-- Elaboration of a list of named child subtrees into a `Cslib` `Term.Env`. -/
def SyntaxTree.elaborateEnv {Tok Var : Type*} [DecidableEq Var]
    (children : List (Var × SyntaxTree Tok Var)) : Term.Env Var :=
  children.map fun p ↦ ⟨p.1, p.2.elaborate⟩

/-- Unfolding equation for `SyntaxTree.elaborate` on a node. -/
@[simp]
theorem SyntaxTree.elaborate_node {Tok Var : Type*} [DecidableEq Var]
    (r : EquivRule Tok Var) (children : List (Var × SyntaxTree Tok Var)) :
    (SyntaxTree.node r children).elaborate =
      Term.multiSubst (SyntaxTree.elaborateEnv children) r.leanPattern := by
  rw [SyntaxTree.elaborate]
  unfold SyntaxTree.elaborateEnv
  congr 1
  induction children with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, t⟩
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (List.cons _) ih

/-- `SyntaxTree.elaborateEnv` on `[]`. -/
@[simp]
theorem SyntaxTree.elaborateEnv_nil {Tok Var : Type*} [DecidableEq Var] :
    SyntaxTree.elaborateEnv (Tok := Tok) (Var := Var) [] = [] := by
  rfl

/-- `SyntaxTree.elaborateEnv` on `(v, t) :: rest`. -/
@[simp]
theorem SyntaxTree.elaborateEnv_cons {Tok Var : Type*} [DecidableEq Var]
    (v : Var) (t : SyntaxTree Tok Var) (rest : List (Var × SyntaxTree Tok Var)) :
    SyntaxTree.elaborateEnv ((v, t) :: rest) =
      ⟨v, t.elaborate⟩ :: SyntaxTree.elaborateEnv rest := by
  rfl

/-- Length of `SyntaxTree.elaborateEnv children`. -/
@[simp]
theorem SyntaxTree.elaborateEnv_length {Tok Var : Type*} [DecidableEq Var]
    (children : List (Var × SyntaxTree Tok Var)) :
    (SyntaxTree.elaborateEnv children).length = children.length := by
  simp [SyntaxTree.elaborateEnv]

/-- Keys of `SyntaxTree.elaborateEnv children` match the keys of `children`. -/
@[simp]
theorem SyntaxTree.elaborateEnv_map_fst {Tok Var : Type*} [DecidableEq Var]
    (children : List (Var × SyntaxTree Tok Var)) :
    (SyntaxTree.elaborateEnv children).map Sigma.fst = children.map Prod.fst := by
  simp [SyntaxTree.elaborateEnv]

/-- Element lookup in `SyntaxTree.elaborateEnv children`. -/
@[simp]
theorem SyntaxTree.elaborateEnv_getElem {Tok Var : Type*} [DecidableEq Var]
    (children : List (Var × SyntaxTree Tok Var)) (i : ℕ)
    (hi : i < (SyntaxTree.elaborateEnv children).length) :
    (SyntaxTree.elaborateEnv children)[i]'hi =
      ⟨(children[i]'(by simpa using hi)).1, (children[i]'(by simpa using hi)).2.elaborate⟩ := by
  simp [SyntaxTree.elaborateEnv]

/-- Membership characterization for `SyntaxTree.elaborateEnv`. -/
theorem SyntaxTree.mem_elaborateEnv_iff {Tok Var : Type*} [DecidableEq Var]
    {children : List (Var × SyntaxTree Tok Var)} {x : Var} {M : Term Var} :
    ⟨x, M⟩ ∈ SyntaxTree.elaborateEnv children ↔
      ∃ t : SyntaxTree Tok Var, (x, t) ∈ children ∧ t.elaborate = M := by
  simp only [SyntaxTree.elaborateEnv, List.mem_map, Prod.exists, Sigma.mk.inj_iff, heq_eq_eq]
  constructor
  · rintro ⟨v, t, hmem, rfl, rfl⟩
    exact ⟨t, hmem, rfl⟩
  · rintro ⟨t, hmem, rfl⟩
    exact ⟨x, t, hmem, rfl, rfl⟩

/-- `SyntaxTree.elaborateEnv` distributes over list append. -/
@[simp]
theorem SyntaxTree.elaborateEnv_append {Tok Var : Type*} [DecidableEq Var]
    (l₁ l₂ : List (Var × SyntaxTree Tok Var)) :
    SyntaxTree.elaborateEnv (l₁ ++ l₂) =
      SyntaxTree.elaborateEnv l₁ ++ SyntaxTree.elaborateEnv l₂ := by
  simp [SyntaxTree.elaborateEnv]

/-- Structural well-formedness of a `SyntaxTree` relative to a list of equivalence rules: every
node uses a rule in `rules`, has unique child variable names covering every external nonterminal
of `r.extPattern`, and has well-formed children. -/
inductive SyntaxTree.WellFormed {Tok Var : Type*} [DecidableEq Var]
    (rules : List (EquivRule Tok Var)) : SyntaxTree Tok Var → Prop where
  /-- Well-formedness of a syntax tree node. -/
  | node (r : EquivRule Tok Var) (children : List (Var × SyntaxTree Tok Var))
      (hr_mem : r ∈ rules)
      (hnodup : (children.map Prod.fst).Nodup)
      (hcover : ∀ v, Symbol.nonterminal v ∈ r.extPattern → ∃ t, (v, t) ∈ children)
      (hchildren : ∀ p ∈ children, SyntaxTree.WellFormed rules p.2) :
      SyntaxTree.WellFormed rules (.node r children)

/-- Predicate stating that every node in a `SyntaxTree` uses a bidirectional (`<==>`) rule from
`rules` with a locally closed Lean pattern. -/
inductive SyntaxTree.IsBidirectionalLC {Tok Var : Type*}
    (rules : List (EquivRule Tok Var)) : SyntaxTree Tok Var → Prop where
  /-- A bidirectional locally closed syntax tree node. -/
  | node (r : EquivRule Tok Var) (children : List (Var × SyntaxTree Tok Var))
      (hr_mem : r ∈ rules)
      (hr_dir : r.direction = .bidirectional)
      (hr_lc : r.leanPattern.LC)
      (hchildren : ∀ p ∈ children, SyntaxTree.IsBidirectionalLC rules p.2) :
      SyntaxTree.IsBidirectionalLC rules (.node r children)

/-- Lean-to-external translation derivation (`main.tex:271-272`): at each node, DSLean matches the
target expression `e` against `Term.multiSubst env r.leanPattern` modulo definitional equality
`DefEq` for a locally closed pattern `r.leanPattern` and locally closed metavariable assignment
`env`, and recursively translates each nonterminal entry of `env`. -/
inductive ToExternalDeriv {Tok Var : Type*} [DecidableEq Var]
    (rules : List (EquivRule Tok Var)) : Term Var → SyntaxTree Tok Var → Prop where
  /-- Single translation step matching `e` against rule `r` via metavariable assignment `env`. -/
  | node (r : EquivRule Tok Var) (children : List (Var × SyntaxTree Tok Var))
      (env : Term.Env Var) (e : Term Var)
      (hr_mem : r ∈ rules)
      (hr_dir : r.direction.allowsToExternal = true)
      (hr_lc : r.leanPattern.LC)
      (henv_lc : Term.envLC env)
      (hdefeq : DefEq (Term.multiSubst env r.leanPattern) e)
      (hkeys : env.map Sigma.fst = children.map Prod.fst)
      (hchildren : ∀ (i : ℕ) (hi : i < env.length) (hi' : i < children.length),
        ToExternalDeriv rules (env[i]'hi).2 (children[i]'hi').2) :
      ToExternalDeriv rules e (.node r children)

/-- Extrinsically typed syntax-tree elaboration derivation over `Cslib`'s simply typed
λ-calculus (`main.tex:257, 302`): each rule pattern is well-typed in `Δ ++ Γ` where `Δ` specifies
the expected types of the nonterminal metavariables, and each child subtree elaborates at the
matching type in `Γ`. -/
inductive TypedSyntaxTree {Tok Var Base : Type*} [DecidableEq Var]
    (rules : List (EquivRule Tok Var)) (Γ : Context Var (Ty Base)) :
    SyntaxTree Tok Var → Ty Base → Prop where
  /-- Typed node whose rule pattern is typed in `Δ ++ Γ` and whose children match `Δ` in `Γ`. -/
  | node (r : EquivRule Tok Var) (children : List (Var × SyntaxTree Tok Var))
      (Δ : Context Var (Ty Base)) (τ : Ty Base)
      (hr_mem : r ∈ rules)
      (hr_dir : r.direction.allowsFromExternal = true)
      (hr_ty : (Δ ++ Γ) ⊢ r.leanPattern ∶ τ)
      (hkeys : Δ.map Sigma.fst = children.map Prod.fst)
      (hchildren : ∀ (i : ℕ) (hi : i < Δ.length) (hi' : i < children.length),
        TypedSyntaxTree rules Γ (children[i]'hi').2 (Δ[i]'hi).2) :
      TypedSyntaxTree rules Γ (.node r children) τ

end RulesAndSyntax

end Papers.arxiv_2602_18657
