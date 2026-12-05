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
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LcAt
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.MultiApp
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.MultiSubst
public import Mathlib.Computability.ContextFreeGrammar
public import Papers.arxiv_2602_18657.Defs

import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Safety
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Congruence
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Properties

/-!
# DSLean Bidirectional Translation Metatheory and Concrete Instantiation

This module proves the core metatheoretic properties described in Sections 2 and 4 of Tate Rowney,
Riyaz Ahuja, Jeremy Avigad, and Sean Welleck, *"DSLean: A Framework for Type-Correct
Interoperability Between Lean 4 and External DSLs"* (`arXiv:2602.18657`,
`main.tex`).

## Main results

* `serialize_mem_toCFG_language`: every well-formed syntax tree serializes to a word in the
  single-category context-free grammar `toCFG rules` (`main.tex:288`).
* `toExternalDeriv_roundTrip_defEq` and `roundTrip_with_parser_defEq`: round-trip definitional
  equality modulo parser inversion (`main.tex:259, 271-272`).
* `fromExternal_toExternal_roundTrip`: bidirectional locally closed syntax trees round-trip from
  elaboration back to the same derivation (`main.tex:259`).
* `elaborate_noninjective_of_unused_extNonterminal` and `not_isBalanced_of_unused_extNonterminal`:
  non-injectivity and irreversibility when an external nonterminal is absent from the Lean pattern
  (`main.tex:227, 269`).
* `typing_multiSubst`, `typedSyntaxTree_elaborate_typing`, and `fullBeta_steps_preserves_typing`:
  preservation of STLC typing across metavariable elaboration and β-reduction
  (`main.tex:257, 302`).
* `multiAbs_multiApp_unused_steps`, `subst_binderDependence_unused_defEq`, and
  `multiAbs_multiApp_steps`: faithfulness of DSLean's λ-abstraction binder-dependence wrapping
  `e'[(λ x₁. ⋯ λ xₙ. ?m) b₁ ⋯ bₙ / ?m]` (`main.tex:274`).
* `superfluous_beta_redex_matches_all`: the superfluous pattern `(λ x. ?m₀) ?m₁` matches every
  locally closed term `e` in a single β-reduction step (`main.tex:276`).
* `typing_fv_subset_dom` and `not_typing_of_escaped_fvar`: scope-escape rejection by the outer
  type-checker after extending metavariable contexts inside binders (`main.tex:304`).
* `translatePython_joint_witness`: unconditional non-degenerate joint-hypothesis witness
  instantiating Section 2's `translate_Python` and `translate_Python_one_way` specifications
  (`main.tex:171-235`).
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

private lemma term_fv_fvar {Var : Type*} [DecidableEq Var] (x : Var) :
    (Term.fvar x).fv = {x} := rfl

private lemma term_fv_app {Var : Type*} [DecidableEq Var] (l r : Term Var) :
    (Term.app l r).fv = l.fv ∪ r.fv := rfl

private lemma term_fv_abs {Var : Type*} [DecidableEq Var] (body : Term Var) :
    (Term.abs body).fv = body.fv := rfl

private lemma term_close_eq {Var : Type*} [DecidableEq Var] (e : Term Var) (u : Var) :
    (e ^* u) = e⟦0 ↜ u⟧ := rfl

private lemma term_multiApp_cons {Var : Type*} (f a : Term Var) (as : List (Term Var)) :
    f.multiApp (a :: as) = (f.app a).multiApp as := rfl

private lemma term_multiSubst_nil {Var : Type*} [DecidableEq Var] (M : Term Var) :
    Term.multiSubst [] M = M := rfl

private lemma term_multiSubst_cons {Var : Type*} [DecidableEq Var]
    (x : Var) (s : Term Var) (E : Term.Env Var) (M : Term Var) :
    Term.multiSubst (⟨x, s⟩ :: E) M = (Term.multiSubst E M)[x := s] := rfl

private lemma term_env_fv_nil {Var : Type*} [DecidableEq Var] :
    Term.Env.fv ([] : Term.Env Var) = ∅ := rfl

private lemma mem_context_dom_iff {α β : Type*} [DecidableEq α] {Γ : Context α β} {x : α} :
    x ∈ Γ.dom ↔ x ∈ Γ.keys := List.mem_toFinset

/-! ### Single-Category Context-Free Grammar Soundness (`main.tex:288`) -/

section CFGSoundness

private lemma find?_serializeChildren_of_mem {Tok Var : Type*} [DecidableEq Var]
    {children : List (Var × SyntaxTree Tok Var)} {v : Var} {t : SyntaxTree Tok Var}
    (hnodup : (children.map Prod.fst).Nodup) (hmem : (v, t) ∈ children) :
    (SyntaxTree.serializeChildren children).find? (fun p ↦ p.1 = v) = some (v, t.serialize) := by
  induction children with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨w, u⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists] at hnodup
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp [SyntaxTree.serializeChildren_cons]
    · have hne : w ≠ v := by
        rintro rfl
        exact hnodup.1 t htail
      simp [SyntaxTree.serializeChildren_cons, hne, ih hnodup.2 htail]

private lemma serializePattern_derives {Tok Var : Type*} [DecidableEq Tok] [DecidableEq Var]
    (rules : List (EquivRule Tok Var))
    (serChildren : List (Var × List Tok)) (pat : List (Symbol Tok Var))
    (hpat : ∀ v, Symbol.nonterminal v ∈ pat →
      ∃ toks, serChildren.find? (fun p ↦ p.1 = v) = some (v, toks) ∧
        (toCFG rules).Derives [Symbol.nonterminal ()] (toks.map Symbol.terminal)) :
    (toCFG rules).Derives (pat.map collapseSymbol)
      ((serializePattern serChildren pat).map Symbol.terminal) := by
  induction pat with
  | nil =>
    rw [serializePattern_nil]
    exact ContextFreeGrammar.Derives.refl (g := toCFG rules) []
  | cons sym rest ih =>
    have ih' := ih fun v hv ↦ hpat v (List.mem_cons_of_mem _ hv)
    cases sym with
    | terminal tok =>
      rw [serializePattern_cons_terminal, List.map_cons]
      exact ContextFreeGrammar.Derives.append_left ih' [Symbol.terminal tok]
    | nonterminal v =>
      rcases hpat v List.mem_cons_self with ⟨toks, hfind, hderiv⟩
      rw [serializePattern_cons_nonterminal, hfind, List.map_append]
      have h1 : (toCFG rules).Derives
          ([Symbol.nonterminal ()] ++ rest.map collapseSymbol)
          (toks.map Symbol.terminal ++ rest.map collapseSymbol) :=
        ContextFreeGrammar.Derives.append_right hderiv (rest.map collapseSymbol)
      have h2 : (toCFG rules).Derives
          (toks.map Symbol.terminal ++ rest.map collapseSymbol)
          (toks.map Symbol.terminal ++ (serializePattern serChildren rest).map Symbol.terminal) :=
        ContextFreeGrammar.Derives.append_left ih' (toks.map Symbol.terminal)
      exact h1.trans h2

/-- Every well-formed `SyntaxTree` over `rules` serializes to a token sequence belonging to the
language of the single-category context-free grammar `toCFG rules` (`main.tex:288`). -/
theorem serialize_mem_toCFG_language {Tok Var : Type*} [DecidableEq Tok] [DecidableEq Var]
    {rules : List (EquivRule Tok Var)} {cst : SyntaxTree Tok Var}
    (hwf : SyntaxTree.WellFormed rules cst) :
    cst.serialize ∈ (toCFG rules).language := by
  rw [ContextFreeGrammar.mem_language_iff]
  induction hwf with
  | node r children hr_mem hnodup hcover _ ih =>
    simp only [SyntaxTree.serialize_node, toCFG_initial]
    have hrule_mem : r.toCFGRule ∈ (toCFG rules).rules :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr_mem, rfl⟩)
    have hstep : (toCFG rules).Produces [Symbol.nonterminal ()]
        (r.extPattern.map collapseSymbol) :=
      ⟨r.toCFGRule, hrule_mem, ContextFreeRule.Rewrites.input_output⟩
    have hpat : (toCFG rules).Derives (r.extPattern.map collapseSymbol)
        ((serializePattern (SyntaxTree.serializeChildren children) r.extPattern).map
          Symbol.terminal) := by
      apply serializePattern_derives rules (SyntaxTree.serializeChildren children) r.extPattern
      intro v hv
      rcases hcover v hv with ⟨t, ht_mem⟩
      refine ⟨t.serialize, find?_serializeChildren_of_mem hnodup ht_mem, ?_⟩
      simpa using ih (v, t) ht_mem
    exact hstep.trans_derives hpat

end CFGSoundness

/-! ### Round-Trip Consistency Modulo Parsing (`main.tex:259, 271-272`) -/

section RoundTrip

private lemma forall₂_of_getElem {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (hlen : l₁.length = l₂.length)
    (h : ∀ (i : ℕ) (hi : i < l₁.length) (hi' : i < l₂.length), R (l₁[i]'hi) (l₂[i]'hi')) :
    List.Forall₂ R l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      refine .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) ?_
      exact ih (by simpa using hlen) fun i hi hi' ↦
        h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')

private lemma toExternalDeriv_elaborate_lc_and_defEq {Tok Var : Type*}
    [DecidableEq Var] [HasFresh Var]
    {rules : List (EquivRule Tok Var)} {e : Term Var} {cst : SyntaxTree Tok Var}
    (h : ToExternalDeriv rules e cst) :
    cst.elaborate.LC ∧ DefEq cst.elaborate e := by
  induction h with
  | node r children env e _ _ hr_lc henv_lc hdefeq hkeys _ ih =>
    have hlen : env.length = children.length := by
      have := congrArg List.length hkeys
      simpa using this
    have helab_lc : Term.envLC (SyntaxTree.elaborateEnv children) := by
      intro x M hmem
      rcases SyntaxTree.mem_elaborateEnv_iff.mp hmem with ⟨t, ht_mem, rfl⟩
      rw [List.mem_iff_getElem] at ht_mem
      rcases ht_mem with ⟨i, hi', hget⟩
      have hi : i < env.length := by omega
      have ht_eq : t = (children[i]'hi').2 := congrArg Prod.snd hget.symm
      rw [ht_eq]
      exact (ih i hi hi').1
    have hfor : List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ DefEq p.2 q.2)
        (SyntaxTree.elaborateEnv children) env := by
      apply forall₂_of_getElem
      · rw [SyntaxTree.elaborateEnv_length, hlen]
      · intro i hi₁ hi₂
        have hi' : i < children.length := by
          rwa [SyntaxTree.elaborateEnv_length] at hi₁
        have hk : (env[i]'hi₂).1 = (children[i]'hi').1 := by
          have := congrArg (fun l ↦ l[i]?) hkeys
          simpa [hi₂, hi'] using this
        rw [SyntaxTree.elaborateEnv_getElem]
        exact ⟨hk.symm, (ih i hi₂ hi').2⟩
    refine ⟨?_, ?_⟩
    · rw [SyntaxTree.elaborate_node]
      exact multiSubst_lc hr_lc helab_lc
    · rw [SyntaxTree.elaborate_node]
      have hcongr := defEq_multiSubst_congr hr_lc helab_lc henv_lc (defEq_refl r.leanPattern) hfor
      exact defEq_trans hcongr hdefeq

/-- Every syntax tree produced by a Lean-to-external translation derivation elaborates to a
locally closed term. -/
theorem toExternalDeriv_elaborate_lc {Tok Var : Type*} [DecidableEq Var] [HasFresh Var]
    {rules : List (EquivRule Tok Var)} {e : Term Var} {cst : SyntaxTree Tok Var}
    (h : ToExternalDeriv rules e cst) : cst.elaborate.LC :=
  (toExternalDeriv_elaborate_lc_and_defEq h).1

/-- Round-trip consistency (`main.tex:272`): if `e` translates to `cst` by checking definitional
equality at every step, elaborating `cst` back into Lean yields a term definitionally equal to
`e`. -/
theorem toExternalDeriv_roundTrip_defEq {Tok Var : Type*} [DecidableEq Var] [HasFresh Var]
    {rules : List (EquivRule Tok Var)} {e : Term Var} {cst : SyntaxTree Tok Var}
    (h : ToExternalDeriv rules e cst) : DefEq cst.elaborate e :=
  (toExternalDeriv_elaborate_lc_and_defEq h).2

/-- Round-trip consistency modulo parser correctness (`main.tex:259, 272`): if `parse` recovers
`cst` from its serialized token stream, then parsing `cst.serialize` and elaborating produces a
term definitionally equal to `e`. -/
theorem roundTrip_with_parser_defEq {Tok Var : Type*} [DecidableEq Var] [HasFresh Var]
    {rules : List (EquivRule Tok Var)} {e : Term Var} {cst : SyntaxTree Tok Var}
    (parse : List Tok → Option (SyntaxTree Tok Var))
    (hparse : parse cst.serialize = some cst)
    (h : ToExternalDeriv rules e cst) :
    ∃ cst', parse cst.serialize = some cst' ∧ DefEq cst'.elaborate e :=
  ⟨cst, hparse, toExternalDeriv_roundTrip_defEq h⟩

/-- External-to-Lean-to-external round-trip (`main.tex:259`): every bidirectional locally closed
syntax tree elaborates to a locally closed term that admits a `ToExternalDeriv` back to the same
syntax tree (and therefore the same serialized token stream). -/
theorem fromExternal_toExternal_roundTrip {Tok Var : Type*} [DecidableEq Var] [HasFresh Var]
    {rules : List (EquivRule Tok Var)} {cst : SyntaxTree Tok Var}
    (hbi : SyntaxTree.IsBidirectionalLC rules cst) :
    cst.elaborate.LC ∧ ToExternalDeriv rules cst.elaborate cst := by
  induction hbi with
  | node r children hr_mem hr_dir hr_lc _ ih =>
    have henv_lc : Term.envLC (SyntaxTree.elaborateEnv children) := by
      intro x M hmem
      rcases SyntaxTree.mem_elaborateEnv_iff.mp hmem with ⟨t, ht_mem, rfl⟩
      exact (ih (x, t) ht_mem).1
    refine ⟨?_, ?_⟩
    · rw [SyntaxTree.elaborate_node]
      exact multiSubst_lc hr_lc henv_lc
    · rw [SyntaxTree.elaborate_node]
      refine ToExternalDeriv.node r children (SyntaxTree.elaborateEnv children)
        (Term.multiSubst (SyntaxTree.elaborateEnv children) r.leanPattern)
        hr_mem (by simp [hr_dir]) hr_lc henv_lc (defEq_refl _)
        (SyntaxTree.elaborateEnv_map_fst children) ?_
      intro i hi hi'
      rw [SyntaxTree.elaborateEnv_getElem]
      exact (ih (children[i]'hi') (List.getElem_mem hi')).2

end RoundTrip

/-! ### Reversibility and Non-Injectivity of Unbalanced Rules (`main.tex:227, 269`) -/

section Reversibility

private lemma subst_eq_self_of_notMem_fv {Var : Type*} [DecidableEq Var]
    {M s : Term Var} {v : Var} (hv : v ∉ M.fv) : M[v := s] = M := by
  induction M with
  | bvar i => rfl
  | fvar x =>
    simp only [term_fv_fvar, Finset.mem_singleton] at hv
    simp [Term.subst_fvar, hv]
  | app l r ihl ihr =>
    simp only [term_fv_app, Finset.mem_union, not_or] at hv
    simp [Term.subst_app, ihl hv.1, ihr hv.2]
  | abs body ih =>
    simp only [term_fv_abs] at hv
    simp [Term.subst_abs, ih hv]

private lemma multiSubst_append {Var : Type*} [DecidableEq Var]
    (E₁ E₂ : Term.Env Var) (M : Term Var) :
    Term.multiSubst (E₁ ++ E₂) M = Term.multiSubst E₁ (Term.multiSubst E₂ M) := by
  induction E₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, s⟩
    simp [term_multiSubst_cons, ih]

/-- Any rule containing an external nonterminal absent from its Lean pattern fails the balance
criterion relative to every ambient constant set (`main.tex:227, 269`). -/
theorem not_isBalanced_of_unused_extNonterminal {Tok Var : Type*} [DecidableEq Var]
    {ambientConsts : Finset Var} {r : EquivRule Tok Var} {v : Var}
    (hext : v ∈ r.extNonterminals) (hlean : v ∉ r.leanPattern.fv) :
    ¬ r.IsBalanced ambientConsts := by
  intro hbal
  rw [EquivRule.isBalanced_iff] at hbal
  rw [hbal, Finset.mem_sdiff] at hext
  exact hlean hext.1

/-- Non-injectivity of elaboration for unbalanced rules (`main.tex:227, 269`): if `v` occurs as an
external nonterminal of `r` but does not occur free in `r.leanPattern` (nor in the elaborations of
the trailing children `post`), then distinct choices `t₁ ≠ t₂` at `v` yield distinct syntax trees
with identical Lean elaborations. -/
theorem elaborate_noninjective_of_unused_extNonterminal {Tok Var : Type*} [DecidableEq Var]
    {r : EquivRule Tok Var} {v : Var}
    (pre post : List (Var × SyntaxTree Tok Var))
    {t₁ t₂ : SyntaxTree Tok Var}
    (hlean : v ∉ r.leanPattern.fv)
    (hpost : v ∉ (SyntaxTree.elaborateEnv post).fv)
    (hne : t₁ ≠ t₂) :
    SyntaxTree.node r (pre ++ (v, t₁) :: post) ≠ SyntaxTree.node r (pre ++ (v, t₂) :: post) ∧
      (SyntaxTree.node r (pre ++ (v, t₁) :: post)).elaborate =
        (SyntaxTree.node r (pre ++ (v, t₂) :: post)).elaborate := by
  constructor
  · intro heq
    have hlist : pre ++ (v, t₁) :: post = pre ++ (v, t₂) :: post :=
      (SyntaxTree.node.inj heq).2
    have hcons := List.append_cancel_left hlist
    have hpair : (v, t₁) = (v, t₂) := List.head_eq_of_cons_eq hcons
    exact hne (Prod.mk.inj hpair).2
  · rw [SyntaxTree.elaborate_node, SyntaxTree.elaborate_node,
      SyntaxTree.elaborateEnv_append, SyntaxTree.elaborateEnv_append,
      SyntaxTree.elaborateEnv_cons, SyntaxTree.elaborateEnv_cons,
      multiSubst_append, multiSubst_append]
    have hv_not : v ∉ (Term.multiSubst (SyntaxTree.elaborateEnv post) r.leanPattern).fv := by
      intro hv
      have hsub := Term.multiSubst_preserves_not_fvar r.leanPattern (SyntaxTree.elaborateEnv post)
      rcases Finset.mem_union.mp (hsub hv) with h1 | h2
      · exact hlean h1
      · exact hpost h2
    have h1 : (Term.multiSubst (SyntaxTree.elaborateEnv post) r.leanPattern)[v := t₁.elaborate] =
        Term.multiSubst (SyntaxTree.elaborateEnv post) r.leanPattern :=
      subst_eq_self_of_notMem_fv hv_not
    have h2 : (Term.multiSubst (SyntaxTree.elaborateEnv post) r.leanPattern)[v := t₂.elaborate] =
        Term.multiSubst (SyntaxTree.elaborateEnv post) r.leanPattern :=
      subst_eq_self_of_notMem_fv hv_not
    simp only [term_multiSubst_cons, h1, h2]

end Reversibility

/-! ### Type Preservation of Elaboration and Reduction (`main.tex:257, 302`) -/

section TypePreservation

private lemma typing_multiSubst_aux {Var Base : Type*} [DecidableEq Var] [HasFresh Var]
    {Θ Δ Γ : Context Var (Ty Base)} {E : Term.Env Var} {M : Term Var} {τ : Ty Base}
    (hM : (Θ ++ Δ ++ Γ) ⊢ M ∶ τ)
    (hkeys : Δ.map Sigma.fst = E.map Sigma.fst)
    (hE : ∀ (i : ℕ) (hi : i < Δ.length) (hi' : i < E.length),
      Γ ⊢ (E[i]'hi').2 ∶ (Δ[i]'hi).2) :
    (Θ ++ Γ) ⊢ Term.multiSubst E M ∶ τ := by
  induction Δ generalizing Θ E with
  | nil =>
    cases E with
    | nil => simpa [term_multiSubst_nil] using hM
    | cons _ _ => simp at hkeys
  | cons b Δ' ih =>
    cases E with
    | nil => simp at hkeys
    | cons e E' =>
      rcases b with ⟨x, σ⟩
      rcases e with ⟨y, s⟩
      simp only [List.map_cons, List.cons.injEq] at hkeys
      rcases hkeys with ⟨hxy, hkeys'⟩
      subst hxy
      have hs : Γ ⊢ s ∶ σ := by
        simpa using hE 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hM' : ((Θ ++ [⟨x, σ⟩]) ++ Δ' ++ Γ) ⊢ M ∶ τ := by
        simpa [List.append_assoc] using hM
      have hE' : ∀ (i : ℕ) (hi : i < Δ'.length) (hi' : i < E'.length),
          Γ ⊢ (E'[i]'hi').2 ∶ (Δ'[i]'hi).2 := by
        intro i hi hi'
        simpa using hE (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
      have hsub := ih hM' hkeys' hE'
      have hsub' : (Θ ++ ⟨x, σ⟩ :: Γ) ⊢ Term.multiSubst E' M ∶ τ := by
        simpa [List.append_assoc] using hsub
      simpa [term_multiSubst_cons] using Typing.subst_aux hsub' hs

/-- Simultaneous metavariable substitution preserves STLC typing (`main.tex:302`): substituting
well-typed terms `Γ ⊢ sᵢ ∶ σᵢ` into a pattern typed under `Δ ++ Γ ⊢ M ∶ τ` yields a well-typed
term `Γ ⊢ Term.multiSubst E M ∶ τ`. -/
theorem typing_multiSubst {Var Base : Type*} [DecidableEq Var] [HasFresh Var]
    {Δ Γ : Context Var (Ty Base)} {E : Term.Env Var} {M : Term Var} {τ : Ty Base}
    (hM : (Δ ++ Γ) ⊢ M ∶ τ)
    (hkeys : Δ.map Sigma.fst = E.map Sigma.fst)
    (hE : ∀ (i : ℕ) (hi : i < Δ.length) (hi' : i < E.length),
      Γ ⊢ (E[i]'hi').2 ∶ (Δ[i]'hi).2) :
    Γ ⊢ Term.multiSubst E M ∶ τ := by
  simpa using typing_multiSubst_aux (Θ := []) (by simpa using hM) hkeys hE

/-- Type preservation of DSLean CST elaboration (`main.tex:257, 302`): every extrinsically typed
syntax tree `TypedSyntaxTree rules Γ cst τ` elaborates to a well-typed term `Γ ⊢ cst.elaborate ∶ τ`.
-/
theorem typedSyntaxTree_elaborate_typing {Tok Var Base : Type*} [DecidableEq Var] [HasFresh Var]
    {rules : List (EquivRule Tok Var)} {Γ : Context Var (Ty Base)}
    {cst : SyntaxTree Tok Var} {τ : Ty Base}
    (ht : TypedSyntaxTree rules Γ cst τ) :
    Γ ⊢ cst.elaborate ∶ τ := by
  induction ht with
  | node r children Δ τ _ _ hr_ty hkeys _ ih =>
    rw [SyntaxTree.elaborate_node]
    apply typing_multiSubst hr_ty
    · rw [SyntaxTree.elaborateEnv_map_fst]
      exact hkeys
    · intro i hi hi'
      have hi'' : i < children.length := by
        rwa [SyntaxTree.elaborateEnv_length] at hi'
      rw [SyntaxTree.elaborateEnv_getElem]
      exact ih i hi hi''

/-- Multi-step full β-reduction preserves STLC typing (iterating `Cslib`'s
`Stlc.FullBeta.preservation`). -/
theorem fullBeta_steps_preserves_typing {Var Base : Type*} [HasFresh Var]
    {Γ : Context Var (Ty Base)} {M N : Term Var} {τ : Ty Base}
    (hM : Γ ⊢ M ∶ τ) (hred : M ↠βᶠ N) : Γ ⊢ N ∶ τ := by
  classical
  induction hred with
  | refl => exact hM
  | tail _ hstep ih => exact Stlc.FullBeta.preservation hstep ih

end TypePreservation

/-! ### Binder-Dependence λ-Abstraction Substitution Faithfulness (`main.tex:274`) -/

section BinderDependence

private lemma close_abs_lc {Var : Type*} [DecidableEq Var] [HasFresh Var]
    {M : Term Var} {x : Var} (hM : M.LC) : (M ^* x).abs.LC := by
  refine LC.abs {x} (M ^* x) fun y hy ↦ ?_
  rw [Term.close_open_to_subst M (Term.fvar y) x hM (LC.fvar y)]
  exact Term.subst_lc hM (LC.fvar y)

/-- `multiAbs` preserves local closure. -/
theorem multiAbs_lc {Var : Type*} [DecidableEq Var] [HasFresh Var]
    (xs : List Var) {M : Term Var} (hM : M.LC) : (multiAbs xs M).LC := by
  induction xs with
  | nil => exact hM
  | cons x rest ih =>
    rw [multiAbs_cons]
    exact close_abs_lc ih

private lemma notMem_multiAbs_fv {Var : Type*} [DecidableEq Var]
    (xs : List Var) {M : Term Var} {y : Var} (hy : y ∉ M.fv) :
    y ∉ (multiAbs xs M).fv := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
    simp only [multiAbs_cons, term_fv_abs, Term.close_var_not_fvar, Finset.mem_erase, not_and]
    intro _
    exact ih

private lemma closeRec_subst_comm {Var : Type*} [DecidableEq Var]
    (k : ℕ) {x y : Var} {b : Term Var} (hxy : x ≠ y) (hyb : y ∉ b.fv) :
    ∀ M : Term Var, (M⟦k ↜ y⟧)[x := b] = (M[x := b])⟦k ↜ y⟧
  | .bvar i => by simp [Term.closeRec_bvar, Term.subst_bvar]
  | .fvar z => by
    by_cases hyz : y = z
    · subst hyz
      simp [Term.closeRec_fvar, Term.subst_fvar, Term.subst_bvar, hxy]
    · by_cases hxz : x = z
      · subst hxz
        simp only [Term.closeRec_fvar, hyz, ↓reduceIte, Term.subst_fvar]
        clear hxy hyz
        have hclose : ∀ (j : ℕ) (t : Term Var), y ∉ t.fv → t⟦j ↜ y⟧ = t := by
          intro j t ht
          induction t generalizing j with
          | bvar _ => simp [Term.closeRec_bvar]
          | fvar w =>
            simp only [term_fv_fvar, Finset.mem_singleton] at ht
            simp [Term.closeRec_fvar, ht]
          | app l r ihl ihr =>
            simp only [term_fv_app, Finset.mem_union, not_or] at ht
            simp [Term.closeRec_app, ihl j ht.1, ihr j ht.2]
          | abs body ih =>
            simp only [term_fv_abs] at ht
            simp [Term.closeRec_abs, ih (j + 1) ht]
        exact (hclose k b hyb).symm
      · simp [Term.closeRec_fvar, Term.subst_fvar, hyz, hxz]
  | .app l r => by
    simp [Term.closeRec_app, Term.subst_app, closeRec_subst_comm k hxy hyb l,
      closeRec_subst_comm k hxy hyb r]
  | .abs body => by
    simp [Term.closeRec_abs, Term.subst_abs, closeRec_subst_comm (k + 1) hxy hyb body]

private lemma multiAbs_subst_comm {Var : Type*} [DecidableEq Var]
    {xs : List Var} {x : Var} {b body : Term Var}
    (hx : x ∉ xs) (hb : ∀ y ∈ xs, y ∉ b.fv) :
    (multiAbs xs body)[x := b] = multiAbs xs (body[x := b]) := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
    have hxy : x ≠ y := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hx' : x ∉ rest := fun h ↦ hx (List.mem_cons_of_mem _ h)
    have hyb : y ∉ b.fv := hb y List.mem_cons_self
    have hb' : ∀ z ∈ rest, z ∉ b.fv := fun z hz ↦ hb z (List.mem_cons_of_mem _ hz)
    simp only [multiAbs_cons, Term.subst_abs, term_close_eq]
    rw [closeRec_subst_comm 0 hxy hyb, ih hx' hb']

/-- Unused bound variables disappear after β-reduction (`main.tex:274`): if `m` is locally closed
and none of `xs` occurs free in `m`, then `(λ x₁. ⋯ λ xₙ. m) b₁ ⋯ bₙ` β-reduces to `m` for any
locally closed arguments `b₁, …, bₙ`. -/
theorem multiAbs_multiApp_unused_steps {Var : Type*} [DecidableEq Var] [HasFresh Var]
    (xs : List Var) (bs : List (Term Var)) {m : Term Var}
    (hm : m.LC) (hunused : ∀ x ∈ xs, x ∉ m.fv)
    (hbs : ∀ b ∈ bs, b.LC) (hlen : bs.length = xs.length) :
    (multiAbs xs m).multiApp bs ↠βᶠ m := by
  induction xs generalizing bs with
  | nil =>
    cases bs with
    | nil => exact Relation.ReflTransGen.refl
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      have hlen' : bs'.length = rest.length := by simpa using hlen
      have hb : b.LC := hbs b List.mem_cons_self
      have hbs' : ∀ b' ∈ bs', b'.LC := fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
      have hrest_lc : (multiAbs rest m).LC := multiAbs_lc rest hm
      have habs_lc : ((multiAbs rest m) ^* x).abs.LC := close_abs_lc hrest_lc
      have hbeta : (((multiAbs rest m) ^* x).abs.app b) ⭢βᶠ
          ((multiAbs rest m) ^* x) ^ b :=
        Xi.base (Beta.beta habs_lc hb)
      have hopen : ((multiAbs rest m) ^* x) ^ b = (multiAbs rest m)[x := b] :=
        Term.close_open_to_subst (multiAbs rest m) b x hrest_lc hb
      have hx_not : x ∉ (multiAbs rest m).fv :=
        notMem_multiAbs_fv rest (hunused x List.mem_cons_self)
      have hsubst : (multiAbs rest m)[x := b] = multiAbs rest m :=
        subst_eq_self_of_notMem_fv hx_not
      have hstep : ((multiAbs (x :: rest) m).multiApp (b :: bs')) ⭢βᶠ
          (multiAbs rest m).multiApp bs' := by
        simp only [multiAbs_cons, term_multiApp_cons]
        rw [hopen, hsubst] at hbeta
        exact Term.step_multiApp_l hbeta hbs'
      have htail := ih bs' (fun y hy ↦ hunused y (List.mem_cons_of_mem _ hy)) hbs' hlen'
      exact Relation.ReflTransGen.head hstep htail

/-- Faithfulness of DSLean's binder-dependence substitution (`main.tex:274`): substituting the
wrapped term `(λ x₁. ⋯ λ xₙ. m) b₁ ⋯ bₙ` for metavariable `mv` in a locally closed pattern `e'`
β-reduces to (and is definitionally equal to) `e'[mv := m]` whenever `m` does not use `xs`. -/
theorem subst_binderDependence_unused_defEq {Var : Type*} [DecidableEq Var] [HasFresh Var]
    (e' m : Term Var) (mv : Var) (xs : List Var) (bs : List (Term Var))
    (he' : e'.LC) (hm : m.LC) (hunused : ∀ x ∈ xs, x ∉ m.fv)
    (hbs : ∀ b ∈ bs, b.LC) (hlen : bs.length = xs.length) :
    e'[mv := (multiAbs xs m).multiApp bs] ↠βᶠ e'[mv := m] ∧
      DefEq (e'[mv := (multiAbs xs m).multiApp bs]) (e'[mv := m]) := by
  have hsteps := multiAbs_multiApp_unused_steps xs bs hm hunused hbs hlen
  have hred : e'[mv := (multiAbs xs m).multiApp bs] ↠βᶠ e'[mv := m] :=
    FullBeta.steps_subst_cong_r e' _ _ hsteps he'
  exact ⟨hred, defEq_of_reflTransGen hred⟩

/-- General β-reduction of DSLean's λ-abstracted metavariable wrapper (`main.tex:274`): when
bound variables `xs` are distinct and fresh for the arguments `bs`, `(λ x₁. ⋯ λ xₙ. body) b₁ ⋯ bₙ`
β-reduces to the sequential substitution of `(xᵢ, bᵢ)` into `body` (so used bound variables bind
to their arguments `bᵢ` while unused ones disappear). -/
theorem multiAbs_multiApp_steps {Var : Type*} [DecidableEq Var] [HasFresh Var]
    (xs : List Var) (bs : List (Term Var)) (body : Term Var)
    (hbody : body.LC) (hnodup : xs.Nodup)
    (hbs : ∀ b ∈ bs, b.LC) (hfresh : ∀ x ∈ xs, ∀ b ∈ bs, x ∉ b.fv)
    (hlen : bs.length = xs.length) :
    (multiAbs xs body).multiApp bs ↠βᶠ
      (List.zip xs bs).foldl (fun acc p ↦ acc[p.1 := p.2]) body := by
  induction xs generalizing bs body with
  | nil =>
    cases bs with
    | nil => exact Relation.ReflTransGen.refl
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      rw [List.nodup_cons] at hnodup
      have hlen' : bs'.length = rest.length := by simpa using hlen
      have hb : b.LC := hbs b List.mem_cons_self
      have hbs' : ∀ b' ∈ bs', b'.LC := fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
      have hrest_lc : (multiAbs rest body).LC := multiAbs_lc rest hbody
      have habs_lc : ((multiAbs rest body) ^* x).abs.LC := close_abs_lc hrest_lc
      have hbeta : (((multiAbs rest body) ^* x).abs.app b) ⭢βᶠ
          ((multiAbs rest body) ^* x) ^ b :=
        Xi.base (Beta.beta habs_lc hb)
      have hopen : ((multiAbs rest body) ^* x) ^ b = (multiAbs rest body)[x := b] :=
        Term.close_open_to_subst (multiAbs rest body) b x hrest_lc hb
      have hcomm : (multiAbs rest body)[x := b] = multiAbs rest (body[x := b]) :=
        multiAbs_subst_comm hnodup.1
          fun y hy ↦ hfresh y (List.mem_cons_of_mem _ hy) b List.mem_cons_self
      have hstep : ((multiAbs (x :: rest) body).multiApp (b :: bs')) ⭢βᶠ
          (multiAbs rest (body[x := b])).multiApp bs' := by
        simp only [multiAbs_cons, term_multiApp_cons]
        rw [hopen, hcomm] at hbeta
        exact Term.step_multiApp_l hbeta hbs'
      have htail := ih bs' (body[x := b]) (Term.subst_lc hbody hb) hnodup.2 hbs'
        (fun y hy b' hb' ↦ hfresh y (List.mem_cons_of_mem _ hy) b' (List.mem_cons_of_mem _ hb'))
        hlen'
      simpa [List.zip_cons_cons, List.foldl_cons] using Relation.ReflTransGen.head hstep htail

end BinderDependence

/-! ### Superfluous Non-Progress β-Redex Pattern (`main.tex:276`) -/

section SuperfluousPattern

/-- The superfluous pattern `(λ x. ?m₀) ?m₁` from `main.tex:276` matches *every* locally closed term
`e` under the assignment `?m₀ ← x, ?m₁ ← e` via a single full β-reduction step, demonstrating why
DSLean deprioritizes patterns that leave the target unchanged modulo one reduction. -/
theorem superfluous_beta_redex_matches_all {Var : Type*} [DecidableEq Var] [HasFresh Var]
    (m₀ m₁ x : Var) {e : Term Var} (he : e.LC) :
    (((Term.fvar m₀)[m₀ := Term.fvar x] ^* x).abs.app ((Term.fvar m₁)[m₁ := e])) ⭢βᶠ e ∧
      DefEq (((Term.fvar m₀)[m₀ := Term.fvar x] ^* x).abs.app ((Term.fvar m₁)[m₁ := e])) e := by
  have habs_lc : ((Term.fvar m₀)[m₀ := Term.fvar x] ^* x).abs.LC := by
    simp only [Term.subst_fvar, ↓reduceIte]
    exact close_abs_lc (LC.fvar x)
  have hbeta :
      (((Term.fvar m₀)[m₀ := Term.fvar x] ^* x).abs.app ((Term.fvar m₁)[m₁ := e])) ⭢βᶠ
        (((Term.fvar m₀)[m₀ := Term.fvar x] ^* x) ^ ((Term.fvar m₁)[m₁ := e])) := by
    have hme : ((Term.fvar m₁)[m₁ := e]).LC := by simpa [Term.subst_fvar] using he
    exact Xi.base (Beta.beta habs_lc hme)
  have hrhs : (((Term.fvar m₀)[m₀ := Term.fvar x] ^* x) ^ ((Term.fvar m₁)[m₁ := e])) = e := by
    simp only [Term.subst_fvar, ↓reduceIte]
    rw [Term.close_open_to_subst (Term.fvar x) e x (LC.fvar x) he]
    simp [Term.subst_fvar]
  rw [hrhs] at hbeta
  exact ⟨hbeta, defEq_of_fullBeta hbeta⟩

end SuperfluousPattern

/-! ### Metavariable Context Extension and Scope-Escape Safety (`main.tex:304`) -/

section ScopeSafety

/-- Every free variable of a well-typed STLC term lies in the domain of its typing context. -/
theorem typing_fv_subset_dom {Var Base : Type*} [DecidableEq Var] [HasFresh Var]
    {Γ : Context Var (Ty Base)} {t : Term Var} {τ : Ty Base}
    (ht : Γ ⊢ t ∶ τ) : t.fv ⊆ Γ.dom := by
  induction ht with
  | @var Γ x σ _ hmem =>
    intro y hy
    simp only [term_fv_fvar, Finset.mem_singleton] at hy
    subst hy
    rw [mem_context_dom_iff]
    exact List.mem_keys_of_mem hmem
  | @abs Γ σ t τ L _ ih =>
    intro y hy
    simp only [term_fv_abs] at hy
    obtain ⟨z, hz⟩ := HasFresh.fresh_exists (L ∪ {y})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz
    have hy_open : y ∈ (t ^ Term.fvar z).fv := by
      rcases Term.open_preserve_not_fvar 0 t (Term.fvar z) with heq | heq
      · change y ∈ (t⟦0 ↝ Term.fvar z⟧).fv
        rw [heq]
        exact Finset.mem_union_left _ hy
      · change y ∈ (t⟦0 ↝ Term.fvar z⟧).fv
        rw [heq]
        exact hy
    have hy_dom := ih z hz.1 hy_open
    rw [mem_context_dom_iff, List.keys_cons, List.mem_cons] at hy_dom
    rcases hy_dom with rfl | hrest
    · exact False.elim (hz.2 rfl)
    · exact mem_context_dom_iff.mpr hrest
  | app _ _ ihl ihr =>
    intro y hy
    simp only [term_fv_app, Finset.mem_union] at hy
    rcases hy with h1 | h2
    · exact ihl h1
    · exact ihr h2

/-- Scope-escape rejection (`main.tex:304`): if extending a metavariable's context inside a binder
`x` causes an outer occurrence to contain `x` free outside the scope of `x` (`x ∉ Γ.dom`), the
type-checker rejects the term for every type `τ`. -/
theorem not_typing_of_escaped_fvar {Var Base : Type*} [DecidableEq Var] [HasFresh Var]
    {Γ : Context Var (Ty Base)} {t : Term Var} {x : Var}
    (hx_fv : x ∈ t.fv) (hx_not : x ∉ Γ.dom) :
    ∀ τ : Ty Base, ¬ (Γ ⊢ t ∶ τ) :=
  fun _ ht ↦ hx_not (typing_fv_subset_dom ht hx_fv)

end ScopeSafety

/-! ### Section 2 `translate_Python` Instantiation and Joint Non-Vacuity (`main.tex:171-235`) -/

section Section2Instantiation

/-- Rule `"True" <==> True` from Section 2 (`main.tex:172`), with ambient constant `0` denoting
`True`. -/
def pyTrueRule : EquivRule String ℕ where
  extPattern := [.terminal "True"]
  leanPattern := Term.fvar 0
  direction := .bidirectional

/-- Rule `"False" <==> False` from Section 2 (`main.tex:173`), with ambient constant `1` denoting
`False`. -/
def pyFalseRule : EquivRule String ℕ where
  extPattern := [.terminal "False"]
  leanPattern := Term.fvar 1
  direction := .bidirectional

/-- Rule `"not" x <==> ¬ x` from Section 2 (`main.tex:188`), with ambient constant `2` denoting
negation and metavariable `10` denoting `x`. -/
def pyNotRule : EquivRule String ℕ where
  extPattern := [.terminal "not", .nonterminal 10]
  leanPattern := Term.app (Term.fvar 2) (Term.fvar 10)
  direction := .bidirectional

/-- One-way projection rule `"(" a "," b ")[0]" ==> a` from Section 2 (`main.tex:232`), with
metavariables `11` (`a`) and `12` (`b`). -/
def pyFstProjRule : EquivRule String ℕ where
  extPattern :=
    [.terminal "(", .nonterminal 11, .terminal ",", .nonterminal 12, .terminal ")[0]"]
  leanPattern := Term.fvar 11
  direction := .fromExternalOnly

/-- Combined Section 2 Python-to-Lean specification (`main.tex:171-235`). -/
def translatePythonRules : List (EquivRule String ℕ) :=
  [pyTrueRule, pyFalseRule, pyNotRule, pyFstProjRule]

/-- Ambient typing context for the Section 2 `translate_Python` constants (`0 : Prop`, `1 : Prop`,
`2 : Prop → Prop`). -/
def translatePythonGamma : Context ℕ (Ty String) :=
  [⟨0, .base "Prop"⟩, ⟨1, .base "Prop"⟩, ⟨2, .base "Prop" ⤳ .base "Prop"⟩]

/-- Syntax tree for `"True"` (`main.tex:175`). -/
def pyTrueTree : SyntaxTree String ℕ := .node pyTrueRule []

/-- Syntax tree for `"False"` (`main.tex:177`). -/
def pyFalseTree : SyntaxTree String ℕ := .node pyFalseRule []

/-- Syntax tree for `"not True"` (`main.tex:190`). -/
def pyNotTrueTree : SyntaxTree String ℕ := .node pyNotRule [(10, pyTrueTree)]

/-- Syntax tree for `"(True, True)[0]"` using the one-way projection rule (`main.tex:232`). -/
def pyProjTrueTrueTree : SyntaxTree String ℕ :=
  .node pyFstProjRule [(11, pyTrueTree), (12, pyTrueTree)]

/-- Syntax tree for `"(True, False)[0]"` using the one-way projection rule (`main.tex:234`). -/
def pyProjTrueFalseTree : SyntaxTree String ℕ :=
  .node pyFstProjRule [(11, pyTrueTree), (12, pyFalseTree)]

/-- Unconditional non-degenerate joint-hypothesis witness instantiating Section 2's
`translate_Python` and `translate_Python_one_way` specifications (`main.tex:171-235`):
1. `"not True"` serializes to `["not", "True"]`, lies in `(toCFG translatePythonRules).language`,
   elaborates to `¬ True` (`app (fvar 2) (fvar 0)`), is well-typed of type `Prop`, and admits a
   bidirectional round-trip derivation;
2. The one-way rule `"(" a "," b ")[0]" ==> a` is unbalanced and non-injective: `"(True, True)[0]"`
   and `"(True, False)[0]"` are distinct well-typed syntax trees with distinct serializations that
   both elaborate to `True` (`fvar 0`). -/
theorem translatePython_joint_witness :
    pyNotTrueTree.serialize = ["not", "True"] ∧
      pyNotTrueTree.serialize ∈ (toCFG translatePythonRules).language ∧
      pyNotTrueTree.elaborate = Term.app (Term.fvar 2) (Term.fvar 0) ∧
      (translatePythonGamma ⊢ pyNotTrueTree.elaborate ∶ (Ty.base "Prop")) ∧
      ToExternalDeriv translatePythonRules pyNotTrueTree.elaborate pyNotTrueTree ∧
      ¬ pyFstProjRule.IsBalanced {0, 1, 2} ∧
      pyProjTrueTrueTree ≠ pyProjTrueFalseTree ∧
      pyProjTrueTrueTree.serialize ≠ pyProjTrueFalseTree.serialize ∧
      pyProjTrueTrueTree.elaborate = pyProjTrueFalseTree.elaborate := by
  have hwf_true : SyntaxTree.WellFormed translatePythonRules pyTrueTree := by
    refine SyntaxTree.WellFormed.node pyTrueRule [] (by simp [translatePythonRules])
      (by simp) ?_ (by simp)
    intro v hv
    simp [pyTrueRule] at hv
  have hwf_notTrue : SyntaxTree.WellFormed translatePythonRules pyNotTrueTree := by
    refine SyntaxTree.WellFormed.node pyNotRule [(10, pyTrueTree)]
      (by simp [translatePythonRules]) (by simp) ?_ ?_
    · intro v hv
      simp only [pyNotRule, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Symbol.nonterminal.injEq, false_or] at hv
      subst hv
      exact ⟨pyTrueTree, List.mem_cons_self⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact hwf_true
  have hbi_true : SyntaxTree.IsBidirectionalLC translatePythonRules pyTrueTree :=
    SyntaxTree.IsBidirectionalLC.node pyTrueRule [] (by simp [translatePythonRules]) rfl
      (LC.fvar 0) (by simp)
  have hbi_notTrue : SyntaxTree.IsBidirectionalLC translatePythonRules pyNotTrueTree := by
    refine SyntaxTree.IsBidirectionalLC.node pyNotRule [(10, pyTrueTree)]
      (by simp [translatePythonRules]) rfl (LC.app (LC.fvar 2) (LC.fvar 10)) ?_
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact hbi_true
  have hok_gamma : translatePythonGamma✓ := by
    simp [translatePythonGamma, Context.haswellformed_def, List.NodupKeys]
  have hok_ext : (⟨10, Ty.base "Prop"⟩ :: translatePythonGamma)✓ := by
    simp [translatePythonGamma, Context.haswellformed_def, List.NodupKeys]
  have hty_true : TypedSyntaxTree translatePythonRules translatePythonGamma
      pyTrueTree (Ty.base "Prop") := by
    refine TypedSyntaxTree.node pyTrueRule [] [] (Ty.base "Prop")
      (by simp [translatePythonRules]) rfl ?_ rfl ?_
    · exact Typing.var hok_gamma (by simp [translatePythonGamma])
    · intro i hi
      simp at hi
  have hty_notTrue : TypedSyntaxTree translatePythonRules translatePythonGamma
      pyNotTrueTree (Ty.base "Prop") := by
    refine TypedSyntaxTree.node pyNotRule [(10, pyTrueTree)] [⟨10, Ty.base "Prop"⟩]
      (Ty.base "Prop") (by simp [translatePythonRules]) rfl ?_ rfl ?_
    · refine Typing.app (σ := Ty.base "Prop") (Typing.var hok_ext ?_) (Typing.var hok_ext ?_)
      · simp [translatePythonGamma]
      · simp
    · intro i hi hi'
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact hty_true
  have hser_notTrue : pyNotTrueTree.serialize = ["not", "True"] := by
    simp [pyNotTrueTree, pyTrueTree, pyNotRule, pyTrueRule]
  have helab_notTrue : pyNotTrueTree.elaborate = Term.app (Term.fvar 2) (Term.fvar 0) := by
    simp [pyNotTrueTree, pyTrueTree, pyNotRule, pyTrueRule, term_multiSubst_nil,
      term_multiSubst_cons, Term.subst_app, Term.subst_fvar]
  have hnoninj :=
    elaborate_noninjective_of_unused_extNonterminal (r := pyFstProjRule) (v := 12)
      [(11, pyTrueTree)] [] (t₁ := pyTrueTree) (t₂ := pyFalseTree)
      (by simp [pyFstProjRule]) (by simp [term_env_fv_nil])
      (by
        intro heq
        have hrule : pyTrueRule = pyFalseRule := (SyntaxTree.node.inj heq).1
        have := congrArg EquivRule.extPattern hrule
        simp [pyTrueRule, pyFalseRule] at this)
  have hser_ne : pyProjTrueTrueTree.serialize ≠ pyProjTrueFalseTree.serialize := by
    simp [pyProjTrueTrueTree, pyProjTrueFalseTree, pyTrueTree, pyFalseTree,
      pyFstProjRule, pyTrueRule, pyFalseRule]
  have hunbal : ¬ pyFstProjRule.IsBalanced {0, 1, 2} :=
    not_isBalanced_of_unused_extNonterminal (v := 12)
      (EquivRule.mem_extNonterminals.mpr (by simp [pyFstProjRule]))
      (by simp [pyFstProjRule])
  refine ⟨hser_notTrue, serialize_mem_toCFG_language hwf_notTrue, helab_notTrue,
    typedSyntaxTree_elaborate_typing hty_notTrue,
    (fromExternal_toExternal_roundTrip hbi_notTrue).2,
    hunbal, hnoninj.1, hser_ne, hnoninj.2⟩

end Section2Instantiation

end Papers.arxiv_2602_18657
