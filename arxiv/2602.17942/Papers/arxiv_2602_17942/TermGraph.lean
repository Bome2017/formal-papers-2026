module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Signature
public import Cslib.Foundations.Relation.Confluence
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Logic.Relation

/-!
# Plump's Ranked Terms, Hypergraphs, Term Graphs, and Collapse

This module formalizes the static structures and collapse rule of Plump's term graph rewriting
framework used in Sections 2 and 3.3–3.4 of Carmosino, Dang, and Jackman (`arXiv:2602.17942`):

- Ranked terms `SigTerm σ Z`, arity well-formedness `WellArity`, substitutions, variable lists,
  left-linearity, term rewrite rules `TermRule σ Z`, and term rewriting `TRS.Step`
  (`03-DeMorgan-Simp.tex:57-75`).
- Hypergraphs `Hypergraph σ` and hypergraph morphisms `HypergraphMorphism`
  (`02-prelims.tex:8`, `03-DeMorgan-Simp.tex:119-128`).
- Finite rooted acyclic unique-result-edge term graphs `TermGraph σ` (`02-prelims.tex:10`),
  root-preserving morphisms `TermGraph.Morphism`, hypergraph isomorphism `TermGraph.Iso`,
  unrolling `termAt` / `term` (`03-DeMorgan-Simp.tex:132-137`), bisimilarity `Bisimilar`
  (`03-DeMorgan-Simp.tex:157-159`), the collapse rule `CollapseStep` (`\label{def:ckt-collapse}`,
  `03-DeMorgan-Simp.tex:196-199`), and maximally shared term graphs `maxSharedGraph`.

Proper term graph rewriting steps and Plump's lifting theorems (Corollary 1.7.4 and
Theorem 1.7.12) are developed in `Papers/arxiv_2602_17942/TermGraphRewrite.lean`.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib.Circuits Relation

/-! ## 1. Ranked Terms, Substitutions, and Term Rewriting Systems -/

/-- Terms `T(σ, Z)` over a ranked signature `σ : Signature.{0}` and variable type `Z`. -/
inductive SigTerm (σ : Signature.{0}) (Z : Type) : Type
  /-- A variable `z ∈ Z`. -/
  | var (z : Z) : SigTerm σ Z
  /-- Application of an operation symbol `f : σ.Op` to a list of argument subterms. -/
  | app (f : σ.Op) (args : List (SigTerm σ Z)) : SigTerm σ Z

namespace SigTerm

variable {σ : Signature.{0}} {Z W : Type}

/-- Arity well-formedness: every application `f(t₁, ..., t_k)` has `k = σ.Arity f`. -/
inductive WellArity : SigTerm σ Z → Prop
  /-- Variables are always arity well-formed. -/
  | var (z : Z) : WellArity (.var z)
  /-- Applications require exact arity match and well-arity arguments. -/
  | app (f : σ.Op) (args : List (SigTerm σ Z)) :
      args.length = σ.Arity f → (∀ t ∈ args, WellArity t) → WellArity (.app f args)

/-- Substitute variables of a term via `τ : Z → SigTerm σ W`. -/
@[expose] def subst (τ : Z → SigTerm σ W) : SigTerm σ Z → SigTerm σ W
  | .var z => τ z
  | .app f args => .app f (args.map (subst τ))

/-- Substitution on a variable returns `τ z`. -/
@[simp] theorem subst_var (τ : Z → SigTerm σ W) (z : Z) :
    (SigTerm.var z).subst τ = τ z := by rw [subst]

/-- Substitution on an application maps over its argument list. -/
@[simp] theorem subst_app (τ : Z → SigTerm σ W) (f : σ.Op) (args : List (SigTerm σ Z)) :
    (SigTerm.app f args).subst τ = .app f (args.map (subst τ)) := by rw [subst]

/-- Structural node count of a `SigTerm`. -/
@[expose] def size : SigTerm σ Z → ℕ
  | .var _ => 1
  | .app _ args => 1 + (args.map size).sum

/-- Size of a variable is `1`. -/
@[simp] theorem size_var (z : Z) : (SigTerm.var (σ := σ) z).size = 1 := by rw [size]

/-- Size of an application is `1` plus the sum of its argument sizes. -/
@[simp] theorem size_app (f : σ.Op) (args : List (SigTerm σ Z)) :
    (SigTerm.app f args).size = 1 + (args.map size).sum := by rw [size]

/-- Every term has positive size. -/
theorem size_pos (t : SigTerm σ Z) : 1 ≤ t.size := by
  cases t <;> simp

private theorem nat_le_sum_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | hx
    · omega
    · have := nat_le_sum_of_mem hx; omega

/-- Every immediate argument of an application has strictly smaller `size`. -/
theorem size_lt_of_mem_args {f : σ.Op} {args : List (SigTerm σ Z)} {u : SigTerm σ Z}
    (hu : u ∈ args) : u.size < (SigTerm.app f args).size := by
  have hle : u.size ≤ (args.map size).sum :=
    nat_le_sum_of_mem (List.mem_map_of_mem hu)
  simp only [size_app]
  omega

/-- Pre-order list of variable occurrences in a term (preserving multiplicity). -/
@[expose] def varList : SigTerm σ Z → List Z
  | .var z => [z]
  | .app _ args => args.flatMap varList

/-- Variable list of a single variable. -/
@[simp] theorem varList_var (z : Z) : (SigTerm.var (σ := σ) z).varList = [z] := by rw [varList]

/-- Variable list of an application is the concatenation of its argument variable lists. -/
@[simp] theorem varList_app (f : σ.Op) (args : List (SigTerm σ Z)) :
    (SigTerm.app f args).varList = args.flatMap varList := by rw [varList]

/-- A term is linear if no variable occurs more than once in it. -/
def IsLinear (t : SigTerm σ Z) : Prop :=
  t.varList.Nodup

/-- Characterization of `IsLinear` via `varList.Nodup`. -/
theorem isLinear_iff (t : SigTerm σ Z) : t.IsLinear ↔ t.varList.Nodup := by
  rfl

/-- Substitution depends only on variables occurring in `t.varList`. -/
theorem subst_congr {τ₁ τ₂ : Z → SigTerm σ W} {t : SigTerm σ Z}
    (h : ∀ z ∈ t.varList, τ₁ z = τ₂ z) : t.subst τ₁ = t.subst τ₂ := by
  match t with
  | .var z =>
    simp only [subst_var]
    exact h z (by simp)
  | .app f args =>
    simp only [subst_app]
    congr 1
    exact List.map_congr_left fun u hu ↦
      subst_congr fun z hz ↦ h z (by simp only [varList_app, List.mem_flatMap]; exact ⟨u, hu, hz⟩)

/-- Substitution preserves `WellArity`. -/
theorem WellArity.subst {τ : Z → SigTerm σ W} {t : SigTerm σ Z}
    (ht : t.WellArity) (hτ : ∀ z ∈ t.varList, (τ z).WellArity) : (t.subst τ).WellArity := by
  match t with
  | .var z =>
    simp only [subst_var]
    exact hτ z (by simp)
  | .app f args =>
    cases ht with
    | app _ _ hlen hall =>
      simp only [subst_app]
      refine WellArity.app f _ (by simp [hlen]) fun u hu ↦ ?_
      rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
      exact WellArity.subst (hall a ha) fun z hz ↦
        hτ z (by simp only [varList_app, List.mem_flatMap]; exact ⟨a, ha, hz⟩)

/-- If `t.subst τ` is arity well-formed, then `τ z` is arity well-formed for every variable `z`
occurring in `t`. -/
theorem WellArity.of_subst_var {τ : Z → SigTerm σ W} {t : SigTerm σ Z}
    (ht : (t.subst τ).WellArity) {z : Z} (hz : z ∈ t.varList) : (τ z).WellArity := by
  match t with
  | .var z' =>
    simp only [varList, List.mem_singleton] at hz
    subst hz
    simpa only [SigTerm.subst] using ht
  | .app f args =>
    simp only [SigTerm.subst] at ht
    cases ht with
    | app _ _ _ hall =>
      simp only [varList, List.mem_flatMap] at hz
      rcases hz with ⟨a, ha, hza⟩
      exact WellArity.of_subst_var (hall _ (List.mem_map_of_mem ha)) hza

/-- List of all subterms of `t` (starting with `t` itself). -/
@[expose] def subterms : SigTerm σ Z → List (SigTerm σ Z)
  | .var z => [.var z]
  | .app f args => .app f args :: args.flatMap subterms

/-- Every term belongs to its own `subterms` list. -/
theorem mem_subterms_self (t : SigTerm σ Z) : t ∈ t.subterms := by
  cases t <;> simp [subterms]

/-- Subterms are downward closed under immediate arguments. -/
theorem mem_subterms_arg {t : SigTerm σ Z} {f : σ.Op} {args : List (SigTerm σ Z)}
    (h : SigTerm.app f args ∈ t.subterms) {u : SigTerm σ Z} (hu : u ∈ args) : u ∈ t.subterms := by
  match t with
  | .var z =>
    simp only [subterms, List.mem_singleton] at h
    cases h
  | .app g gargs =>
    simp only [subterms, List.mem_cons, List.mem_flatMap] at h ⊢
    rcases h with heq | ⟨a, ha, hsub⟩
    · cases heq
      exact Or.inr ⟨u, hu, mem_subterms_self u⟩
    · exact Or.inr ⟨a, ha, mem_subterms_arg hsub hu⟩

/-- Every subterm of `t` has size at most `t.size`. -/
theorem size_le_of_mem_subterms {u t : SigTerm σ Z} (h : u ∈ t.subterms) : u.size ≤ t.size := by
  match t with
  | .var z =>
    simp only [subterms, List.mem_singleton] at h
    subst h; exact le_rfl
  | .app f args =>
    simp only [subterms, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨a, ha, hsub⟩
    · exact le_rfl
    · exact le_trans (size_le_of_mem_subterms hsub) (Nat.le_of_lt (size_lt_of_mem_args ha))

/-- Every subterm of a well-arity term is well-arity. -/
theorem WellArity.of_mem_subterms {u t : SigTerm σ Z} (ht : t.WellArity) (h : u ∈ t.subterms) :
    u.WellArity := by
  match t with
  | .var z =>
    simp only [subterms, List.mem_singleton] at h
    subst h; exact ht
  | .app f args =>
    cases ht with
    | app _ _ _ hall =>
      simp only [subterms, List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨a, ha, hsub⟩
      · exact WellArity.app f args ‹_› hall
      · exact WellArity.of_mem_subterms (hall a ha) hsub

/-- Every variable occurring in a subterm of `t` occurs in `t.varList`. -/
theorem mem_varList_of_mem_subterms {u t : SigTerm σ Z} (h : u ∈ t.subterms) {z : Z}
    (hz : z ∈ u.varList) : z ∈ t.varList := by
  match t with
  | .var w =>
    simp only [subterms, List.mem_singleton] at h
    subst h; exact hz
  | .app f args =>
    simp only [subterms, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨a, ha, hsub⟩
    · exact hz
    · simp only [varList, List.mem_flatMap]
      exact ⟨a, ha, mem_varList_of_mem_subterms hsub hz⟩

/-- List of all non-variable subterms of `t`. -/
@[expose] def nonVarSubterms : SigTerm σ Z → List (SigTerm σ Z)
  | .var _ => []
  | .app f args => .app f args :: args.flatMap nonVarSubterms

/-- Every element of `nonVarSubterms` is an application (not a variable). -/
theorem not_isVar_of_mem_nonVarSubterms {u t : SigTerm σ Z} (h : u ∈ t.nonVarSubterms) :
    ∀ z, u ≠ .var z := by
  match t with
  | .var _ => simp [nonVarSubterms] at h
  | .app f args =>
    simp only [nonVarSubterms, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨a, _, ha⟩
    · intro z hc; cases hc
    · exact not_isVar_of_mem_nonVarSubterms ha

/-- Every element of `nonVarSubterms` belongs to `subterms`. -/
theorem mem_subterms_of_mem_nonVarSubterms {u t : SigTerm σ Z} (h : u ∈ t.nonVarSubterms) :
    u ∈ t.subterms := by
  match t with
  | .var _ => simp [nonVarSubterms] at h
  | .app f args =>
    simp only [nonVarSubterms, List.mem_cons, List.mem_flatMap] at h
    simp only [subterms, List.mem_cons, List.mem_flatMap]
    rcases h with rfl | ⟨a, ha, hsub⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, mem_subterms_of_mem_nonVarSubterms hsub⟩

/-- Every non-variable element of `subterms` belongs to `nonVarSubterms`. -/
theorem mem_nonVarSubterms_of_mem_subterms {f : σ.Op} {args : List (SigTerm σ Z)}
    {t : SigTerm σ Z} (h : SigTerm.app f args ∈ t.subterms) :
    SigTerm.app f args ∈ t.nonVarSubterms := by
  match t with
  | .var _ =>
    simp only [subterms, List.mem_singleton] at h
    cases h
  | .app g gargs =>
    simp only [subterms, List.mem_cons, List.mem_flatMap] at h
    simp only [nonVarSubterms, List.mem_cons, List.mem_flatMap]
    rcases h with heq | ⟨a, ha, hsub⟩
    · exact Or.inl heq
    · exact Or.inr ⟨a, ha, mem_nonVarSubterms_of_mem_subterms hsub⟩

end SigTerm

/-- A term rewrite rule `ℓ → r` over `(σ, Z)` (`03-DeMorgan-Simp.tex:66`):
`ℓ` is not a variable, every variable of `r` occurs in `ℓ`, and both sides respect arities. -/
structure TermRule (σ : Signature.{0}) (Z : Type) where
  /-- Left-hand side pattern `ℓ`. -/
  lhs : SigTerm σ Z
  /-- Right-hand side template `r`. -/
  rhs : SigTerm σ Z
  /-- Left-hand side is not a bare variable. -/
  lhs_not_var : ∀ z : Z, lhs ≠ .var z
  /-- Every variable in `rhs` also appears in `lhs`. -/
  vars_subset : ∀ z : Z, z ∈ rhs.varList → z ∈ lhs.varList
  /-- Arity well-formedness of `lhs`. -/
  lhs_wellArity : lhs.WellArity
  /-- Arity well-formedness of `rhs`. -/
  rhs_wellArity : rhs.WellArity

/-- A term rewriting system (TRS) is a predicate (set) of term rewrite rules. -/
abbrev TRS (σ : Signature.{0}) (Z : Type) : Type :=
  TermRule σ Z → Prop

namespace TRS

variable {σ : Signature.{0}} {Z : Type}

/-- A TRS is left-linear if the left-hand side of every rule has no repeated variables. -/
def IsLeftLinear (R : TRS σ Z) : Prop :=
  ∀ rule : TermRule σ Z, R rule → rule.lhs.IsLinear

/-- Characterization of `IsLeftLinear`. -/
theorem isLeftLinear_iff (R : TRS σ Z) :
    R.IsLeftLinear ↔ ∀ rule : TermRule σ Z, R rule → rule.lhs.IsLinear := by
  rfl

/-- Every rule of a left-linear TRS has a linear left-hand side. -/
theorem IsLeftLinear.lhs_isLinear {R : TRS σ Z} (h : R.IsLeftLinear) {rule : TermRule σ Z}
    (hrule : R rule) : rule.lhs.IsLinear := by
  exact h rule hrule

/-- Ground term rewriting relation `→_R` (`03-DeMorgan-Simp.tex:68-75`, Plump Definition 4.1) on
closed terms `SigTerm σ Empty`. -/
inductive Step (R : TRS σ Z) : SigTerm σ Empty → SigTerm σ Empty → Prop
  /-- Root rewrite step `σ(ℓ) → σ(r)` for a rule `ℓ → r ∈ R`. -/
  | root {rule : TermRule σ Z} (hrule : R rule) (τ : Z → SigTerm σ Empty) :
      Step R (rule.lhs.subst τ) (rule.rhs.subst τ)
  /-- Contextual rewrite step inside one argument of an application. -/
  | arg (f : σ.Op) (pre post : List (SigTerm σ Empty)) {a a' : SigTerm σ Empty} :
      Step R a a' → Step R (.app f (pre ++ a :: post)) (.app f (pre ++ a' :: post))

private theorem star_congr_list {R : TRS σ Z} (f : σ.Op) (pre : List (SigTerm σ Empty))
    {xs ys : List (SigTerm σ Empty)} (h : List.Forall₂ (ReflTransGen (Step R)) xs ys) :
    ReflTransGen (Step R) (.app f (pre ++ xs)) (.app f (pre ++ ys)) := by
  induction h generalizing pre with
  | nil => exact .refl
  | @cons a b xs' ys' hab hrest ih =>
    have hstep_head : ReflTransGen (Step R) (.app f (pre ++ a :: xs'))
        (.app f (pre ++ b :: xs')) := by
      clear hrest ih
      induction hab with
      | refl => exact .refl
      | tail _ hxy ihx => exact ihx.tail (Step.arg f pre xs' hxy)
    have htail : ReflTransGen (Step R) (.app f ((pre ++ [b]) ++ xs'))
        (.app f ((pre ++ [b]) ++ ys')) := ih (pre ++ [b])
    simp only [List.append_assoc, List.singleton_append] at htail
    exact hstep_head.trans htail

/-- Congruence of `ReflTransGen (Step R)` across a `List.Forall₂` of argument reductions. -/
theorem star_congr_args {R : TRS σ Z} (f : σ.Op) {xs ys : List (SigTerm σ Empty)}
    (h : List.Forall₂ (ReflTransGen (Step R)) xs ys) :
    ReflTransGen (Step R) (.app f xs) (.app f ys) :=
  star_congr_list f [] h

private theorem plus_congr_list {R : TRS σ Z} (f : σ.Op) (pre : List (SigTerm σ Empty))
    {xs ys : List (SigTerm σ Empty)} (h : List.Forall₂ (ReflTransGen (Step R)) xs ys)
    (hplus : ∃ k : ℕ, ∃ (hkx : k < xs.length) (hky : k < ys.length),
      TransGen (Step R) xs[k] ys[k]) :
    TransGen (Step R) (.app f (pre ++ xs)) (.app f (pre ++ ys)) := by
  induction h generalizing pre with
  | nil => rcases hplus with ⟨_, hkx, _, _⟩; cases hkx
  | @cons a b xs' ys' hab hrest ih =>
    rcases hplus with ⟨k, hkx, hky, hk⟩
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hk
      have hhead : TransGen (Step R) (.app f (pre ++ a :: xs')) (.app f (pre ++ b :: xs')) := by
        clear hrest ih hab hkx hky
        induction hk with
        | single h1 => exact TransGen.single (Step.arg f pre xs' h1)
        | tail _ hbc ih' => exact ih'.tail (Step.arg f pre xs' hbc)
      have htail : ReflTransGen (Step R) (.app f ((pre ++ [b]) ++ xs'))
          (.app f ((pre ++ [b]) ++ ys')) := star_congr_list f (pre ++ [b]) hrest
      simp only [List.append_assoc, List.singleton_append] at htail
      exact TransGen.trans_left hhead htail
    | succ k' =>
      simp only [List.getElem_cons_succ] at hk
      have hhead : ReflTransGen (Step R) (.app f (pre ++ a :: xs'))
          (.app f (pre ++ b :: xs')) := by
        clear hrest ih hkx hky hk
        induction hab with
        | refl => exact .refl
        | tail _ hxy ihx => exact ihx.tail (Step.arg f pre xs' hxy)
      have htail : TransGen (Step R) (.app f ((pre ++ [b]) ++ xs'))
          (.app f ((pre ++ [b]) ++ ys')) :=
        ih (pre ++ [b]) ⟨k', Nat.lt_of_succ_lt_succ hkx, Nat.lt_of_succ_lt_succ hky, hk⟩
      simp only [List.append_assoc, List.singleton_append] at htail
      exact TransGen.trans_right hhead htail

/-- Congruence of `TransGen (Step R)` when all arguments reduce in `≥ 0` steps and at least one
argument reduces in `≥ 1` step. -/
theorem plus_congr_args {R : TRS σ Z} (f : σ.Op) {xs ys : List (SigTerm σ Empty)}
    (h : List.Forall₂ (ReflTransGen (Step R)) xs ys)
    (hplus : ∃ k : ℕ, ∃ (hkx : k < xs.length) (hky : k < ys.length),
      TransGen (Step R) xs[k] ys[k]) :
    TransGen (Step R) (.app f xs) (.app f ys) :=
  plus_congr_list f [] h hplus

/-- Every ground term rewrite step `TRS.Step R` preserves arity well-formedness. -/
theorem Step.wellArity_of {R : TRS σ Z} {t t' : SigTerm σ Empty}
    (h : Step R t t') (ht : t.WellArity) : t'.WellArity := by
  induction h with
  | @root rule _ τ =>
    exact rule.rhs_wellArity.subst fun z hz ↦ ht.of_subst_var (rule.vars_subset z hz)
  | @arg f pre post a a' _ ih =>
    cases ht with
    | app _ _ hlen hall =>
      refine SigTerm.WellArity.app f _ (by simpa using hlen) fun u hu ↦ ?_
      simp only [List.mem_append, List.mem_cons] at hu
      rcases hu with hpre | rfl | hpost
      · exact hall u (by simp [hpre])
      · exact ih (hall a (by simp))
      · exact hall u (by simp [hpost])

/-- The subtype of arity-well-formed ground terms `T(σ)` over ranked signature `σ`. -/
abbrev WellArityTerm (σ : Signature.{0}) : Type :=
  { t : SigTerm σ Empty // t.WellArity }

/-- Ground term rewriting restricted to arity-well-formed terms `WellArityTerm σ`. -/
def WellArityStep (R : TRS σ Z) (t₁ t₂ : WellArityTerm σ) : Prop :=
  Step R t₁.val t₂.val

/-- Characterization of `WellArityStep`. -/
theorem wellArityStep_iff (R : TRS σ Z) (t₁ t₂ : WellArityTerm σ) :
    WellArityStep R t₁ t₂ ↔ Step R t₁.val t₂.val := by
  rfl

end TRS

/-! ## 2. Hypergraphs, Term Graphs, Morphisms, Bisimilarity, and Collapse -/

/-- A general labeled hypergraph `⟨V, E, lab, res, args⟩` over signature `σ` (`02-prelims.tex:8`).
-/
structure Hypergraph (σ : Signature.{0}) : Type 1 where
  /-- Vertex (wire) type. -/
  V : Type
  /-- Hyperedge (gate) type. -/
  E : Type
  /-- Label of each hyperedge. -/
  lab : E → σ.Op
  /-- Result vertex `res(e)` of each hyperedge. -/
  res : E → V
  /-- Argument vertex string `arg(e)` of each hyperedge. -/
  args : E → List V
  /-- Attachment string length matches `σ.Arity (lab e)`. -/
  args_length : ∀ e : E, (args e).length = σ.Arity (lab e)

/-- Hypergraph morphism `f = (f_V, f_E) : G → H` preserving labels and attachments
(`\label{def:morphism}`, `03-DeMorgan-Simp.tex:119-128`). -/
structure HypergraphMorphism {σ : Signature.{0}} (G H : Hypergraph σ) : Type where
  /-- Vertex map `f_V`. -/
  fV : G.V → H.V
  /-- Edge map `f_E`. -/
  fE : G.E → H.E
  /-- Label preservation `lab_H(f_E(e)) = lab_G(e)`. -/
  map_lab : ∀ e : G.E, H.lab (fE e) = G.lab e
  /-- Result-node preservation `res_H(f_E(e)) = f_V(res_G(e))`. -/
  map_res : ∀ e : G.E, H.res (fE e) = fV (G.res e)
  /-- Argument-node string preservation `arg_H(f_E(e)) = map f_V (arg_G(e))`. -/
  map_args : ∀ e : G.E, H.args (fE e) = (G.args e).map fV

/-- A finite term graph over ranked signature `σ` (`02-prelims.tex:10`):
vertices `Fin numNodes` (each the result node of its unique hyperedge), rooted at `root` with
every vertex reachable from `root`, and acyclic (`WellFounded` child relation). -/
structure TermGraph (σ : Signature.{0}) : Type where
  /-- Number of vertices (equivalently hyperedges). -/
  numNodes : ℕ
  /-- Distinguished root (output) vertex. -/
  root : Fin numNodes
  /-- Operation symbol labeling the unique hyperedge of each vertex. -/
  lab : Fin numNodes → σ.Op
  /-- Ordered argument vertices of the unique hyperedge of each vertex. -/
  args : Fin numNodes → List (Fin numNodes)
  /-- Each hyperedge's argument count matches its label's arity. -/
  args_length : ∀ v : Fin numNodes, (args v).length = σ.Arity (lab v)
  /-- Every vertex is reachable from `root`. -/
  reachable : ∀ v : Fin numNodes, ReflTransGen (fun p c ↦ c ∈ args p) root v
  /-- Acyclicity: the child relation is well-founded (no directed cycles). -/
  acyclic : WellFounded (fun c p ↦ c ∈ args p)

namespace TermGraph

variable {σ : Signature.{0}}

/-- Direct parent-to-child adjacency relation `Child G p c` (`c` is an argument of `p`). -/
def Child (G : TermGraph σ) (p c : Fin G.numNodes) : Prop :=
  c ∈ G.args p

/-- Characterization of `Child G p c` as list membership `c ∈ G.args p`. -/
theorem child_iff (G : TermGraph σ) (p c : Fin G.numNodes) : G.Child p c ↔ c ∈ G.args p := by
  rfl

/-- Every vertex is reachable from `G.root` along `G.Child`. -/
theorem reachable_child (G : TermGraph σ) (v : Fin G.numNodes) :
    ReflTransGen G.Child G.root v := by
  exact G.reachable v

/-- Reverse transitive closure of `G.Child` is well-founded (from acyclicity). -/
theorem wf_transGen_child_rev (G : TermGraph σ) :
    WellFounded (fun c p : Fin G.numNodes ↦ TransGen G.Child p c) := by
  have h1 : WellFounded (TransGen (fun c p ↦ G.Child p c)) := G.acyclic.transGen
  have heq : (fun c p ↦ TransGen G.Child p c) = TransGen (fun c p ↦ G.Child p c) := by
    funext c p
    exact propext transGen_swap
  rwa [heq]

/-- Acyclicity of `G` implies `TransGen G.Child` is irreflexive. -/
theorem transGen_child_irrefl (G : TermGraph σ) (v : Fin G.numNodes) :
    ¬ TransGen G.Child v v :=
  G.wf_transGen_child_rev.irrefl.irrefl v

/-- Canonical embedding of a `TermGraph σ` as a `Hypergraph σ` with `E = V = Fin numNodes` and
`res = id`. -/
def toHypergraph (G : TermGraph σ) : Hypergraph σ where
  V := Fin G.numNodes
  E := Fin G.numNodes
  lab := G.lab
  res := id
  args := G.args
  args_length := G.args_length

/-- A root-preserving hypergraph morphism between term graphs (`\label{def:morphism}`,
`03-DeMorgan-Simp.tex:119-128`). Because each vertex has a unique edge (`res = id`), `f_E = f_V`.
-/
structure Morphism (G H : TermGraph σ) : Type where
  /-- Underlying vertex/edge map. -/
  toFun : Fin G.numNodes → Fin H.numNodes
  /-- Root preservation. -/
  map_root : toFun G.root = H.root
  /-- Label preservation. -/
  map_lab : ∀ v : Fin G.numNodes, H.lab (toFun v) = G.lab v
  /-- Argument attachment preservation. -/
  map_args : ∀ v : Fin G.numNodes, H.args (toFun v) = (G.args v).map toFun

/-- Every `TermGraph.Morphism` induces a `HypergraphMorphism` on underlying hypergraphs. -/
def Morphism.toHypergraphMorphism {G H : TermGraph σ} (f : Morphism G H) :
    HypergraphMorphism G.toHypergraph H.toHypergraph where
  fV := f.toFun
  fE := f.toFun
  map_lab := f.map_lab
  map_res := fun _ ↦ rfl
  map_args := f.map_args

/-- Identity morphism on a term graph. -/
def Morphism.id (G : TermGraph σ) : Morphism G G where
  toFun := _root_.id
  map_root := rfl
  map_lab := fun _ ↦ rfl
  map_args := fun _ ↦ by simp

/-- Composition of root-preserving term graph morphisms. -/
def Morphism.comp {G H K : TermGraph σ} (g : Morphism H K) (f : Morphism G H) : Morphism G K where
  toFun := g.toFun ∘ f.toFun
  map_root := by simp [f.map_root, g.map_root]
  map_lab v := (g.map_lab (f.toFun v)).trans (f.map_lab v)
  map_args v := by simp [g.map_args, f.map_args, List.map_map]

/-- Every root-preserving morphism between term graphs is surjective (by root reachability). -/
theorem Morphism.surjective {G H : TermGraph σ} (f : Morphism G H) :
    Function.Surjective f.toFun := by
  intro w
  have hreach := H.reachable w
  induction hreach with
  | refl => exact ⟨G.root, f.map_root⟩
  | @tail u w' _ hstep ih =>
    rcases ih with ⟨v, rfl⟩
    rw [f.map_args v] at hstep
    rcases List.mem_map.mp hstep with ⟨a, _, ha⟩
    exact ⟨a, ha⟩

/-- Hypergraph isomorphism of term graphs: a bijective root-preserving morphism. -/
def Iso (G H : TermGraph σ) : Prop :=
  ∃ f : Morphism G H, Function.Bijective f.toFun

/-- Characterization of `Iso G H`. -/
theorem iso_iff (G H : TermGraph σ) :
    Iso G H ↔ ∃ f : Morphism G H, Function.Bijective f.toFun := by
  rfl

/-- Term graph isomorphism is reflexive. -/
theorem Iso.refl (G : TermGraph σ) : Iso G G :=
  ⟨Morphism.id G, Function.bijective_id⟩

/-- Term graph isomorphism is transitive. -/
theorem Iso.trans {G H K : TermGraph σ} (h₁ : Iso G H) (h₂ : Iso H K) : Iso G K := by
  rcases h₁ with ⟨f, hf⟩
  rcases h₂ with ⟨g, hg⟩
  exact ⟨g.comp f, hg.comp hf⟩

/-- Term graph isomorphism is symmetric. -/
theorem Iso.symm {G H : TermGraph σ} (h : Iso G H) : Iso H G := by
  rcases h with ⟨f, hf⟩
  let e := Equiv.ofBijective f.toFun hf
  refine ⟨⟨e.symm, ?_, ?_, ?_⟩, e.symm.bijective⟩
  · apply e.injective
    simp [e, f.map_root]
  · intro w
    have hlab := f.map_lab (e.symm w)
    have hew : f.toFun (e.symm w) = w := e.apply_symm_apply w
    rw [hew] at hlab
    exact hlab.symm
  · intro w
    have hew : f.toFun (e.symm w) = w := e.apply_symm_apply w
    have harg := f.map_args (e.symm w)
    rw [hew] at harg
    rw [harg, List.map_map]
    have hcomp : e.symm ∘ f.toFun = _root_.id := funext fun x ↦ e.symm_apply_apply x
    rw [hcomp, List.map_id]

/-- **Term representation `term_G(v)`** (`03-DeMorgan-Simp.tex:132-137`, Plump 3.2) defined by
well-founded recursion on acyclicity. -/
noncomputable def termAt (G : TermGraph σ) : Fin G.numNodes → SigTerm σ Empty :=
  G.acyclic.fix fun v rec ↦
    .app (G.lab v) ((G.args v).attach.map fun ⟨c, hc⟩ ↦ rec c hc)

/-- Unfolding equation for `termAt`. -/
theorem termAt_eq (G : TermGraph σ) (v : Fin G.numNodes) :
    G.termAt v = .app (G.lab v) ((G.args v).map G.termAt) := by
  conv_lhs => unfold termAt; rw [WellFounded.fix_eq]
  congr 1
  change ((G.args v).attach.map fun ⟨c, _⟩ ↦ G.termAt c) = (G.args v).map G.termAt
  exact List.map_attach_eq_pmap.trans (by simp)

/-- Every vertex unrolling is arity well-formed. -/
theorem termAt_wellArity (G : TermGraph σ) (v : Fin G.numNodes) : (G.termAt v).WellArity := by
  induction v using G.acyclic.induction with
  | h v ih =>
    rw [G.termAt_eq v]
    refine SigTerm.WellArity.app _ _ (by simp [G.args_length v]) fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨c, hc, rfl⟩
    exact ih c hc

/-- Root unrolling `term(G) = term_G(root_G)` (`03-DeMorgan-Simp.tex:136`). -/
noncomputable def term (G : TermGraph σ) : SigTerm σ Empty :=
  G.termAt G.root

/-- Equation relating `G.term` to `G.termAt G.root`. -/
theorem term_eq_termAt_root (G : TermGraph σ) : G.term = G.termAt G.root := by
  rfl

/-- The root unrolling `G.term` is arity well-formed. -/
theorem term_wellArity (G : TermGraph σ) : G.term.WellArity := by
  exact G.termAt_wellArity G.root

/-- **Bisimilarity** (`03-DeMorgan-Simp.tex:157-159`): `G ∼ H` iff `term(G) = term(H)`. -/
def Bisimilar (G H : TermGraph σ) : Prop :=
  G.term = H.term

/-- Characterization of `Bisimilar G H` as equality of root terms. -/
theorem bisimilar_iff (G H : TermGraph σ) : Bisimilar G H ↔ G.term = H.term := by
  rfl

/-- Every root-preserving morphism preserves `termAt` at every vertex. -/
theorem Morphism.termAt_map {G H : TermGraph σ} (f : Morphism G H) (v : Fin G.numNodes) :
    H.termAt (f.toFun v) = G.termAt v := by
  induction v using G.acyclic.induction with
  | h v ih =>
    rw [H.termAt_eq, G.termAt_eq, f.map_lab v, f.map_args v, List.map_map]
    congr 1
    exact List.map_congr_left fun c hc ↦ ih c hc

/-- Every root-preserving morphism preserves the root term `term(G) = term(H)`. -/
theorem Morphism.term_eq {G H : TermGraph σ} (f : Morphism G H) : H.term = G.term := by
  unfold term
  rw [← f.map_root]
  exact f.termAt_map G.root

/-- **Collapse Rule** (`\label{def:ckt-collapse}`, `03-DeMorgan-Simp.tex:196-199`):
`G ≻ H` if there is a non-injective root-preserving hypergraph morphism `G → H`. -/
def CollapseStep (G H : TermGraph σ) : Prop :=
  ∃ f : Morphism G H, ¬ Function.Injective f.toFun

/-- Characterization of `CollapseStep`. -/
theorem collapseStep_iff (G H : TermGraph σ) :
    CollapseStep G H ↔ ∃ f : Morphism G H, ¬ Function.Injective f.toFun := by rfl

/-- A collapse step preserves the represented term `term(G) = term(H)`. -/
theorem CollapseStep.term_eq {G H : TermGraph σ} (h : CollapseStep G H) :
    G.term = H.term := by
  rcases h with ⟨f, _⟩
  exact f.term_eq.symm

/-- Every collapse step strictly decreases vertex count `H.numNodes < G.numNodes`. -/
theorem CollapseStep.numNodes_lt {G H : TermGraph σ} (h : CollapseStep G H) :
    H.numNodes < G.numNodes := by
  rcases h with ⟨f, hninj⟩
  have hsurj : Function.Surjective f.toFun := f.surjective
  have hle : H.numNodes ≤ G.numNodes := by
    have := Fintype.card_le_of_surjective f.toFun hsurj
    simpa using this
  by_contra hge
  have heq : G.numNodes = H.numNodes := by omega
  let e : Fin H.numNodes ≃ Fin G.numNodes := finCongr heq.symm
  have hinj_comp : Function.Injective (e ∘ f.toFun) :=
    Finite.injective_iff_surjective.mpr (e.surjective.comp hsurj)
  exact hninj (fun a b hab ↦ hinj_comp (congrArg e hab))

/-! ## 3. Maximally Shared Term Graph `maxSharedGraph` and Collapse Normal Forms -/

section MaxShared

private def closedOp : SigTerm σ Empty → σ.Op
  | .var z => z.elim
  | .app f _ => f

private def closedArgs : SigTerm σ Empty → List (SigTerm σ Empty)
  | .var z => z.elim
  | .app _ a => a

private theorem closedTerm_eq (t : SigTerm σ Empty) :
    t = .app (closedOp t) (closedArgs t) := by
  cases t with
  | var z => exact z.elim
  | app _ _ => rfl

private theorem closedArgs_length {t : SigTerm σ Empty} (ht : t.WellArity) :
    (closedArgs t).length = σ.Arity (closedOp t) := by
  cases ht with
  | var z => exact z.elim
  | app _ _ hlen _ => exact hlen

private theorem subterm_reachable_from_root (t : SigTerm σ Empty) :
    ∀ u ∈ t.subterms, ReflTransGen (fun p c : SigTerm σ Empty ↦ c ∈ closedArgs p) t u := by
  match t with
  | .var z => exact z.elim
  | .app f args =>
    intro u hu
    simp only [SigTerm.subterms, List.mem_cons, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨a, ha, hsub⟩
    · exact .refl
    · exact ReflTransGen.head ha (subterm_reachable_from_root a u hsub)

private noncomputable def subtermDedup (t : SigTerm σ Empty) : List (SigTerm σ Empty) :=
  @List.dedup _ (Classical.decEq _) t.subterms

private noncomputable def idxClosed (L : List (SigTerm σ Empty)) (u : SigTerm σ Empty) : ℕ :=
  @List.idxOf _ (@instBEqOfDecidableEq _ (Classical.decEq _)) u L

private theorem mem_subtermDedup (t u : SigTerm σ Empty) :
    u ∈ subtermDedup t ↔ u ∈ t.subterms := by
  let _ : DecidableEq (SigTerm σ Empty) := Classical.decEq _
  exact List.mem_dedup

private theorem nodup_subtermDedup (t : SigTerm σ Empty) : (subtermDedup t).Nodup := by
  let _ : DecidableEq (SigTerm σ Empty) := Classical.decEq _
  exact List.nodup_dedup _

private theorem idxClosed_lt {L : List (SigTerm σ Empty)} {u : SigTerm σ Empty} (h : u ∈ L) :
    idxClosed L u < L.length := by
  let _ : DecidableEq (SigTerm σ Empty) := Classical.decEq _
  exact List.idxOf_lt_length_of_mem h

private theorem getElem_idxClosed {L : List (SigTerm σ Empty)} {u : SigTerm σ Empty} (h : u ∈ L) :
    L[idxClosed L u]'(idxClosed_lt h) = u := by
  let _ : DecidableEq (SigTerm σ Empty) := Classical.decEq _
  exact List.getElem_idxOf (idxClosed_lt h)

private theorem idxClosed_getElem_of_nodup {L : List (SigTerm σ Empty)} (hnd : L.Nodup)
    (i : ℕ) (hi : i < L.length) : idxClosed L L[i] = i := by
  have hlt : idxClosed L L[i] < L.length := idxClosed_lt (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnd).mp (getElem_idxClosed (List.getElem_mem hi))

/-- The canonical **maximally shared term graph** `M(t)` of a well-arity ground term
`t : SigTerm σ Empty`: vertices are the distinct subterms of `t`, root is `t`, and `termAt` is
injective. -/
noncomputable def maxSharedGraph (t : SigTerm σ Empty) (ht : t.WellArity) : TermGraph σ :=
  let L := subtermDedup t
  have htL : t ∈ L := (mem_subtermDedup t t).mpr (SigTerm.mem_subterms_self t)
  have hargMem : ∀ (v : Fin L.length) {u : SigTerm σ Empty}, u ∈ closedArgs L[v.val] → u ∈ L := by
    intro v u hu
    have hv : L[v.val] ∈ t.subterms := (mem_subtermDedup t _).mp (List.getElem_mem v.isLt)
    rw [closedTerm_eq L[v.val]] at hv
    exact (mem_subtermDedup t _).mpr (SigTerm.mem_subterms_arg hv hu)
  { numNodes := L.length
    root := ⟨idxClosed L t, idxClosed_lt htL⟩
    lab := fun v ↦ closedOp L[v.val]
    args := fun v ↦ (closedArgs L[v.val]).attach.map fun ⟨u, hu⟩ ↦
      ⟨idxClosed L u, idxClosed_lt (hargMem v hu)⟩
    args_length := fun v ↦ by
      simp only [List.length_map, List.length_attach]
      exact closedArgs_length
        (ht.of_mem_subterms ((mem_subtermDedup t _).mp (List.getElem_mem v.isLt)))
    reachable := by
      intro v
      have hv_mem : L[v.val] ∈ t.subterms := (mem_subtermDedup t _).mp (List.getElem_mem v.isLt)
      have hpath := subterm_reachable_from_root t L[v.val] hv_mem
      have hgen : ∀ u : SigTerm σ Empty,
          ReflTransGen (fun p c ↦ c ∈ closedArgs p) t u →
          ∀ hu : u ∈ L,
            ReflTransGen
              (fun p c : Fin L.length ↦
                c ∈ (closedArgs L[p.val]).attach.map fun ⟨w, hw⟩ ↦
                  ⟨idxClosed L w, idxClosed_lt (hargMem p hw)⟩)
              ⟨idxClosed L t, idxClosed_lt htL⟩
              ⟨idxClosed L u, idxClosed_lt hu⟩ := by
        intro u hp
        induction hp with
        | refl => intro _; exact .refl
        | @tail p c htp hpc ih =>
          intro hc
          have hp_sub : p ∈ t.subterms := by
            clear ih hpc hc
            induction htp with
            | refl => exact SigTerm.mem_subterms_self t
            | @tail a b _ hab iha =>
              rw [closedTerm_eq a] at iha
              exact SigTerm.mem_subterms_arg iha hab
          have hpL : p ∈ L := (mem_subtermDedup t p).mpr hp_sub
          refine (ih hpL).tail ?_
          have hget : L[idxClosed L p]'(idxClosed_lt hpL) = p := getElem_idxClosed hpL
          have hpc' : c ∈ closedArgs (L[idxClosed L p]'(idxClosed_lt hpL)) := hget.symm ▸ hpc
          exact List.mem_map.mpr ⟨⟨c, hpc'⟩, List.mem_attach _ _, rfl⟩
      have hfin := hgen L[v.val] hpath (List.getElem_mem v.isLt)
      have hidx_eq : (⟨idxClosed L L[v.val], idxClosed_lt (List.getElem_mem v.isLt)⟩ :
          Fin L.length) = v := by
        apply Fin.ext
        exact idxClosed_getElem_of_nodup (nodup_subtermDedup t) v.val v.isLt
      rwa [hidx_eq] at hfin
    acyclic := by
      refine Subrelation.wf (r := InvImage (· < ·) (fun v : Fin L.length ↦ L[v.val].size))
        ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
      intro c p hcp
      rcases List.mem_map.mp hcp with ⟨⟨u, hu⟩, _, rfl⟩
      change (L[idxClosed L u]'(idxClosed_lt (hargMem p hu))).size < L[p.val].size
      rw [getElem_idxClosed (hargMem p hu)]
      have hlt := SigTerm.size_lt_of_mem_args (f := closedOp L[p.val]) hu
      rwa [← closedTerm_eq L[p.val]] at hlt }

private theorem maxSharedGraph_termAt (t : SigTerm σ Empty) (ht : t.WellArity)
    (v : Fin (maxSharedGraph t ht).numNodes) :
    (maxSharedGraph t ht).termAt v = (subtermDedup t)[v.val] := by
  induction v using (maxSharedGraph t ht).acyclic.induction with
  | h v ih =>
    rw [(maxSharedGraph t ht).termAt_eq]
    change SigTerm.app (closedOp (subtermDedup t)[v.val]) _ = _
    conv_rhs => rw [closedTerm_eq (subtermDedup t)[v.val]]
    congr 1
    apply List.ext_getElem
    · simp [maxSharedGraph]
    · intro i hi₁ hi₂
      rw [List.getElem_map, ih _ (List.getElem_mem (by simpa using hi₁))]
      simp only [maxSharedGraph, List.getElem_map, List.getElem_attach]
      have hv : (subtermDedup t)[v.val] ∈ t.subterms :=
        (mem_subtermDedup t _).mp (List.getElem_mem v.isLt)
      rw [closedTerm_eq (subtermDedup t)[v.val]] at hv
      exact getElem_idxClosed ((mem_subtermDedup t _).mpr
        (SigTerm.mem_subterms_arg hv (List.getElem_mem hi₂)))

/-- The root term of `maxSharedGraph t ht` is `t`. -/
theorem maxSharedGraph_term (t : SigTerm σ Empty) (ht : t.WellArity) :
    (maxSharedGraph t ht).term = t := by
  unfold term
  rw [maxSharedGraph_termAt]
  exact getElem_idxClosed ((mem_subtermDedup t t).mpr (SigTerm.mem_subterms_self t))

/-- `termAt` is injective on `maxSharedGraph t ht`. -/
theorem maxSharedGraph_termAt_injective (t : SigTerm σ Empty) (ht : t.WellArity) :
    Function.Injective (maxSharedGraph t ht).termAt := by
  intro u v huv
  rw [maxSharedGraph_termAt, maxSharedGraph_termAt] at huv
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (nodup_subtermDedup t)).mp huv

private theorem termAt_mem_subterms (G : TermGraph σ) (v : Fin G.numNodes) :
    G.termAt v ∈ G.term.subterms := by
  have hreach := G.reachable v
  induction hreach with
  | refl => exact SigTerm.mem_subterms_self _
  | @tail u w _ huw ih =>
    rw [G.termAt_eq u] at ih
    exact SigTerm.mem_subterms_arg ih (List.mem_map_of_mem huw)

/-- Canonical collapsing morphism from any term graph `G` to `maxSharedGraph G.term`. -/
noncomputable def morphismToMaxShared (G : TermGraph σ) :
    Morphism G (maxSharedGraph G.term G.term_wellArity) :=
  let L := subtermDedup G.term
  have hmem : ∀ v : Fin G.numNodes, G.termAt v ∈ L :=
    fun v ↦ (mem_subtermDedup G.term _).mpr (termAt_mem_subterms G v)
  { toFun := fun v ↦ ⟨idxClosed L (G.termAt v), idxClosed_lt (hmem v)⟩
    map_root := by apply Fin.ext; rfl
    map_lab := fun v ↦ by
      change closedOp (L[idxClosed L (G.termAt v)]'(idxClosed_lt (hmem v))) = G.lab v
      rw [getElem_idxClosed (hmem v), G.termAt_eq v]
      rfl
    map_args := fun v ↦ by
      have hget : L[idxClosed L (G.termAt v)]'(idxClosed_lt (hmem v)) = G.termAt v :=
        getElem_idxClosed (hmem v)
      have hca : closedArgs (L[idxClosed L (G.termAt v)]'(idxClosed_lt (hmem v))) =
          (G.args v).map G.termAt := by
        rw [hget, G.termAt_eq v]; rfl
      apply List.ext_getElem
      · simp only [maxSharedGraph, List.length_map, List.length_attach]
        change (closedArgs (L[idxClosed L (G.termAt v)]'(idxClosed_lt (hmem v)))).length =
          (G.args v).length
        rw [hca, List.length_map]
      · intro i hi₁ hi₂
        apply Fin.ext
        have hi_a : i < (G.args v).length := by simpa using hi₂
        have hi_ca :
            i < (closedArgs (L[idxClosed L (G.termAt v)]'(idxClosed_lt (hmem v)))).length := by
          rw [hca, List.length_map]; exact hi_a
        simp only [maxSharedGraph, List.getElem_map, List.getElem_attach]
        change idxClosed L
            ((closedArgs (L[idxClosed L (G.termAt v)]'(idxClosed_lt (hmem v))))[i]'hi_ca) =
          idxClosed L (G.termAt ((G.args v)[i]'hi_a))
        congr 1
        simp [hca] }

/-- A term graph `G` is in collapse-normal form iff `G.termAt` is injective. -/
theorem normal_collapseStep_iff_termAt_injective (G : TermGraph σ) :
    Normal CollapseStep G ↔ Function.Injective G.termAt := by
  constructor
  · intro hnf u v huv
    by_contra hne
    let f := morphismToMaxShared G
    have hnotinj : ¬ Function.Injective f.toFun := by
      intro hinj
      apply hne
      apply hinj
      apply Fin.ext
      change idxClosed (subtermDedup G.term) (G.termAt u) =
        idxClosed (subtermDedup G.term) (G.termAt v)
      rw [huv]
    exact hnf ⟨maxSharedGraph G.term G.term_wellArity, f, hnotinj⟩
  · intro hinj
    rintro ⟨H, f, hnotinj⟩
    apply hnotinj
    intro u v huv
    apply hinj
    rw [← f.termAt_map u, ← f.termAt_map v, huv]

/-- Every collapse-normal term graph `G` is isomorphic to `maxSharedGraph G.term`. -/
theorem iso_maxShared_of_normal_collapseStep {G : TermGraph σ}
    (hnf : Normal CollapseStep G) :
    Iso G (maxSharedGraph G.term G.term_wellArity) := by
  let f := morphismToMaxShared G
  have hinj : Function.Injective f.toFun := by
    by_contra hnotinj
    exact hnf ⟨maxSharedGraph G.term G.term_wellArity, f, hnotinj⟩
  exact ⟨f, hinj, f.surjective⟩

end MaxShared

end TermGraph

end Papers.arxiv_2602_17942
