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

public import Papers.arxiv_2607_16443.Supports
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Data-Complexity NP-Hardness of Deletion Robustness (`Destroy`)

This module formalizes Section 6 (`main.tex:611-637`) of Thapa and Staab, *Causality and Minimal
Supports in Recursive Datalog* (`arXiv:2607.16443`):

* Definition `def:destroy`: for a fixed positive Datalog program `P` and fixed Boolean intensional
  atom `A₀`, the promise decision problem `Destroy(P, A₀)` (`destroyPromiseProblem P A₀`) asks,
  given disjoint finite `EDB`-databases `D_ex, D_en` and a bound `k` with `P ∪ (D_ex ∪ D_en) ⊨ A₀`,
  whether some `Δ ⊆ D_en` of size at most `k` destroys entailment of `A₀`.
* Proposition `prop:nphard`: there exist a fixed positive nonrecursive Datalog program `vcProg`
  (`Goal ← R(x, y), P(x), P(y)`) and a fixed nullary intensional atom `vcGoalAtom` such that
  `Destroy(vcProg, vcGoalAtom)` is NP-hard in data complexity (`prop_nphard_promise` for the promise
  problem and `prop_nphard` also transferring NP-hardness to the language of yes-instances).

The proof reduces from `Cslib.Complexity.VertexCover` (proved NP-hard in `CslibFrontier` via
Cook–Levin and Karp's chain) using polynomial-time multi-tape Turing machines over binary
encodings.
-/

public section

namespace Papers.arxiv_2607_16443

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Definition `def:destroy`: the `Destroy(P, A₀)` decision problem -/

/-- An encoded input `(D_ex, D_en, k)` to the deletion-robustness threshold problem
`Destroy(P, A₀)` (`main.tex:616-623`). -/
@[ext]
structure DestroyInput (Sig : Signature) (Const : Type*) where
  /-- The list of exogenous extensional facts `D_ex`. -/
  exog : List (EdbAtom Sig Const)
  /-- The list of endogenous extensional facts `D_en`. -/
  endog : List (EdbAtom Sig Const)
  /-- The deletion budget `k`. -/
  k : ℕ

/-- The binary encoding of `DestroyInput Sig Const` from an encoding of extensional atoms. -/
def encDestroyInput {Sig : Signature} {Const : Type*}
    (encEdb : EdbAtom Sig Const ↪ List Bool) : DestroyInput Sig Const ↪ List Bool where
  toFun x :=
    encPair (encList encEdb) (encPair (encList encEdb) encNat) (x.exog, x.endog, x.k)
  inj' x y h := by
    have hpair := (encPair (encList encEdb) (encPair (encList encEdb) encNat)).injective h
    rcases x with ⟨ex₁, en₁, k₁⟩
    rcases y with ⟨ex₂, en₂, k₂⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl, rfl⟩
    rfl

namespace DestroyInput

variable {Sig : Signature} {Var Const : Type*}

/-- The promise condition of `Destroy(P, A₀)`: `D_ex` and `D_en` are disjoint and
`P ∪ (D_ex ∪ D_en) ⊨ A₀` (`main.tex:618-619`). -/
def IsValid [DecidableEq Const]
    (P : Program Sig Var Const) (A₀ : IdbAtom Sig Const) (x : DestroyInput Sig Const) : Prop :=
  Disjoint x.exog.toFinset x.endog.toFinset ∧
    Entails P (x.exog.toFinset ∪ x.endog.toFinset) (.inr A₀)

theorem isValid_iff [DecidableEq Const]
    {P : Program Sig Var Const} {A₀ : IdbAtom Sig Const} {x : DestroyInput Sig Const} :
    x.IsValid P A₀ ↔
      Disjoint x.exog.toFinset x.endog.toFinset ∧
        Entails P (x.exog.toFinset ∪ x.endog.toFinset) (.inr A₀) := by rfl

/-- The yes-condition of `Destroy(P, A₀)`: there exists `Δ ⊆ D_en` with `|Δ| ≤ k` such that
`P ∪ (D_ex ∪ (D_en \ Δ)) ⊭ A₀` (`main.tex:620-622`). -/
def HasDestroyingDeletion [DecidableEq Const]
    (P : Program Sig Var Const) (A₀ : IdbAtom Sig Const) (x : DestroyInput Sig Const) : Prop :=
  ∃ Δ : Database Sig Const, Δ ⊆ x.endog.toFinset ∧ Δ.card ≤ x.k ∧
    ¬ Entails P (x.exog.toFinset ∪ (x.endog.toFinset \ Δ)) (.inr A₀)

theorem hasDestroyingDeletion_iff [DecidableEq Const]
    {P : Program Sig Var Const} {A₀ : IdbAtom Sig Const} {x : DestroyInput Sig Const} :
    x.HasDestroyingDeletion P A₀ ↔
      ∃ Δ : Database Sig Const, Δ ⊆ x.endog.toFinset ∧ Δ.card ≤ x.k ∧
        ¬ Entails P (x.exog.toFinset ∪ (x.endog.toFinset \ Δ)) (.inr A₀) := by rfl

end DestroyInput

/-- Definition `def:destroy` (`main.tex:616-623`): the promise problem `Destroy(P, A₀)` for a fixed
positive Datalog program `P` and fixed intensional atom `A₀`. -/
def destroyPromiseProblem {Sig : Signature} {Var Const : Type*}
    [DecidableEq Const]
    (P : Program Sig Var Const) (A₀ : IdbAtom Sig Const) :
    PromiseProblem (DestroyInput Sig Const) where
  yes := { x | x.IsValid P A₀ ∧ x.HasDestroyingDeletion P A₀ }
  no := { x | x.IsValid P A₀ ∧ ¬ x.HasDestroyingDeletion P A₀ }
  disjoint := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2

theorem mem_destroyPromiseProblem_yes_iff {Sig : Signature} {Var Const : Type*}
    [DecidableEq Const]
    {P : Program Sig Var Const} {A₀ : IdbAtom Sig Const} {x : DestroyInput Sig Const} :
    x ∈ (destroyPromiseProblem P A₀).yes ↔
      x.IsValid P A₀ ∧ x.HasDestroyingDeletion P A₀ := by rfl

theorem mem_destroyPromiseProblem_no_iff {Sig : Signature} {Var Const : Type*}
    [DecidableEq Const]
    {P : Program Sig Var Const} {A₀ : IdbAtom Sig Const} {x : DestroyInput Sig Const} :
    x ∈ (destroyPromiseProblem P A₀).no ↔
      x.IsValid P A₀ ∧ ¬ x.HasDestroyingDeletion P A₀ := by rfl

/-! ### The fixed nonrecursive program `Goal ← R(x, y), P(x), P(y)` -/

/-- Extensional predicates of the Vertex Cover reduction: binary `R` and unary `P`. -/
inductive VcEdb : Type
  | rel
  | pred
  deriving DecidableEq

/-- Intensional predicates of the Vertex Cover reduction: nullary `Goal`. -/
inductive VcIdb : Type
  | goal
  deriving DecidableEq

instance instFintypeVcIdb : Fintype VcIdb where
  elems := {.goal}
  complete | .goal => Finset.mem_singleton_self _

/-- Signature with binary EDB predicate `R`, unary EDB predicate `P`, and nullary Boolean IDB
predicate `Goal` (`main.tex:630-631`). -/
abbrev vcSig : Signature where
  EDB := VcEdb
  IDB := VcIdb
  edbArity
    | .rel => 2
    | .pred => 1
  idbArity
    | .goal => 0

/-- Ground exogenous edge fact `R(a, b)`. -/
@[expose] def vcRelAtom (a b : ℕ) : EdbAtom vcSig ℕ :=
  ⟨.rel, fun i => if i.1 = 0 then a else b⟩

/-- Ground endogenous vertex fact `P(a)`. -/
@[expose] def vcPredAtom (a : ℕ) : EdbAtom vcSig ℕ :=
  ⟨.pred, fun _ => a⟩

/-- The fixed Boolean (nullary) intensional goal atom `Goal`. -/
@[expose] def vcGoalAtom : IdbAtom vcSig ℕ :=
  ⟨.goal, Fin.elim0⟩

theorem vcGoalAtom_nullary : vcSig.idbArity vcGoalAtom.pred = 0 := rfl

theorem vcRelAtom_ne_vcPredAtom (a b c : ℕ) : vcRelAtom a b ≠ vcPredAtom c := by
  intro h
  have hp := congrArg Atom.pred h
  exact VcEdb.noConfusion hp

theorem vcRelAtom_injective {a₁ b₁ a₂ b₂ : ℕ}
    (h : vcRelAtom a₁ b₁ = vcRelAtom a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : a₁ = a₂ :=
    congrArg (fun a : EdbAtom vcSig ℕ =>
      match a with | ⟨.rel, f⟩ => f ⟨0, by decide⟩ | ⟨.pred, _⟩ => 0) h
  have h1 : b₁ = b₂ :=
    congrArg (fun a : EdbAtom vcSig ℕ =>
      match a with | ⟨.rel, f⟩ => f ⟨1, by decide⟩ | ⟨.pred, _⟩ => 0) h
  exact ⟨h0, h1⟩

theorem vcPredAtom_injective {a₁ a₂ : ℕ} (h : vcPredAtom a₁ = vcPredAtom a₂) : a₁ = a₂ :=
  congrArg (fun a : EdbAtom vcSig ℕ =>
    match a with | ⟨.pred, f⟩ => f ⟨0, by decide⟩ | ⟨.rel, _⟩ => 0) h

private def vcRelTermAtom : EdbTermAtom vcSig (Fin 2) ℕ :=
  ⟨.rel, fun i => if i.1 = 0 then .var 0 else .var 1⟩

private def vcPredTermAtom (v : Fin 2) : EdbTermAtom vcSig (Fin 2) ℕ :=
  ⟨.pred, fun _ => .var v⟩

/-- The single nonrecursive rule `Goal ← R(x, y), P(x), P(y)` (`main.tex:630-631`). -/
def vcRule : Rule vcSig (Fin 2) ℕ where
  head := ⟨.goal, Fin.elim0⟩
  body := [.inl vcRelTermAtom, .inl (vcPredTermAtom 0), .inl (vcPredTermAtom 1)]
  safe := by
    intro v hv
    rw [Atom.hasVar_iff] at hv
    obtain ⟨i, _⟩ := hv
    exact Fin.elim0 i

/-- The fixed positive nonrecursive Datalog program `{ Goal ← R(x, y), P(x), P(y) }`. -/
def vcProg : Program vcSig (Fin 2) ℕ :=
  {vcRule}

/-- `vcProg` is nonrecursive because its single rule body contains only extensional atoms. -/
theorem vcProg_isNonrecursive : IsNonrecursive vcProg := by
  refine isNonrecursive_of_forall_body_edb ?_
  intro r hr b hb
  have hr' : r = vcRule := Finset.mem_singleton.mp hr
  subst hr'
  simp only [vcRule, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> rfl

private theorem eval_vcRelTerm (ν : Fin 2 → ℕ) :
    vcRelTermAtom.eval ν = vcRelAtom (ν 0) (ν 1) := by
  change Atom.mk (arity := vcSig.edbArity) VcEdb.rel _ = Atom.mk VcEdb.rel _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem eval_vcPredTerm (ν : Fin 2 → ℕ) (v : Fin 2) :
    (vcPredTermAtom v).eval ν = vcPredAtom (ν v) := by
  change Atom.mk (arity := vcSig.edbArity) VcEdb.pred _ = Atom.mk VcEdb.pred _
  congr 1

private theorem eval_vcGoalHead (ν : Fin 2 → ℕ) : vcRule.head.eval ν = vcGoalAtom := by
  change Atom.mk (arity := vcSig.idbArity) VcIdb.goal _ = Atom.mk VcIdb.goal _
  congr 1
  funext i
  exact Fin.elim0 i

/-- Exact semantic characterization of entailment for `vcProg` and `vcGoalAtom`:
`vcProg ∪ D ⊨ Goal` iff some `R(a, b)`, `P(a)`, `P(b)` all belong to `D`. -/
theorem vcProg_entails_goal_iff {D : Database vcSig ℕ} :
    Entails vcProg D (.inr vcGoalAtom) ↔
      ∃ a b : ℕ, vcRelAtom a b ∈ D ∧ vcPredAtom a ∈ D ∧ vcPredAtom b ∈ D := by
  constructor
  · intro h
    rw [entails_inr_iff] at h
    obtain ⟨n, hn⟩ := mem_leastFixpoint_iff.mp h
    induction n with
    | zero =>
      rw [kleeneSeq_zero] at hn
      exact False.elim hn
    | succ n ih =>
      rw [kleeneSeq_succ] at hn
      rcases hn with hprev | himm
      · exact ih hprev
      · obtain ⟨r, hr, ν, _, hbody, _⟩ := mem_immediateConsequence_iff.mp himm
        have hr' : r = vcRule := Finset.mem_singleton.mp hr
        subst hr'
        have hrel : vcRelAtom (ν 0) (ν 1) ∈ D := by
          have := hbody (.inl vcRelTermAtom) (by simp [vcRule])
          rw [bodyAtomSatisfied_inl, eval_vcRelTerm] at this
          exact this
        have hp0 : vcPredAtom (ν 0) ∈ D := by
          have := hbody (.inl (vcPredTermAtom 0)) (by simp [vcRule])
          rw [bodyAtomSatisfied_inl, eval_vcPredTerm] at this
          exact this
        have hp1 : vcPredAtom (ν 1) ∈ D := by
          have := hbody (.inl (vcPredTermAtom 1)) (by simp [vcRule])
          rw [bodyAtomSatisfied_inl, eval_vcPredTerm] at this
          exact this
        exact ⟨ν 0, ν 1, hrel, hp0, hp1⟩
  · rintro ⟨a, b, hrel, hp0, hp1⟩
    let ν : Fin 2 → ℕ := fun i => if i.1 = 0 then a else b
    have hhead : vcRule.head.eval ν = vcGoalAtom := eval_vcGoalHead ν
    rw [← hhead]
    refine entails_of_rule (P := vcProg) (r := vcRule) (ν := ν) (Finset.mem_singleton_self _) ?_
    intro x hx
    simp only [vcRule, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [evalTermAtom_inl, entails_inl_iff, eval_vcRelTerm]
      exact hrel
    · rw [evalTermAtom_inl, entails_inl_iff, eval_vcPredTerm]
      exact hp0
    · rw [evalTermAtom_inl, entails_inl_iff, eval_vcPredTerm]
      exact hp1

/-! ### Binary encoding of `vcSig` EDB atoms and polynomial-time Vertex Cover reduction -/

private def vcEdbAtomToSum (a : EdbAtom vcSig ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  match a with
  | ⟨.rel, args⟩ => Sum.inl (args ⟨0, by decide⟩, args ⟨1, by decide⟩)
  | ⟨.pred, args⟩ => Sum.inr (args ⟨0, by decide⟩)

private theorem vcEdbAtomToSum_injective : Function.Injective vcEdbAtomToSum := by
  rintro ⟨p₁, args₁⟩ ⟨p₂, args₂⟩ h
  cases p₁ <;> cases p₂
  · simp only [vcEdbAtomToSum, Sum.inl.injEq, Prod.mk.injEq] at h
    congr 1
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  · cases h
  · cases h
  · simp only [vcEdbAtomToSum, Sum.inr.injEq] at h
    congr 1
    funext i
    fin_cases i
    exact h

/-- Binary encoding of ground EDB atoms over `vcSig`: `R(a, b)` maps to `.inl (a, b)` and
`P(a)` maps to `.inr a`. -/
def encVcEdbAtom : EdbAtom vcSig ℕ ↪ List Bool where
  toFun a := encSum (encPair encNat encNat) encNat (vcEdbAtomToSum a)
  inj' _ _ h := vcEdbAtomToSum_injective ((encSum (encPair encNat encNat) encNat).injective h)

/-- Polynomial-time many-one reduction from `Cslib.Complexity.VertexCover` to
`Destroy(vcProg, vcGoalAtom)` (`main.tex:630-637`).

When `x.k ≤ |V|`, the reduction forms the disjoint union of `x.graph` (vertices shifted by `+ 2`)
with one fresh edge `{0, 1}` and raises the deletion budget to `x.k + 1`, guaranteeing the
entailment promise even when `x.graph` has no edges. When `x.k > |V|` (so `x ∉ VertexCover`), it
emits a fixed valid no-instance with budget `0`. -/
def vcToDestroy (x : VertexCoverInstance) : DestroyInput vcSig ℕ :=
  if x.k ≤ x.graph.vertices.toFinset.card then
    { exog := vcRelAtom 0 1 ::
        ((VertexCover.declaredEdges x.graph).filter (fun e => decide (e.1 ≠ e.2))).map
          (fun e => vcRelAtom (e.1 + 2) (e.2 + 2))
      endog := vcPredAtom 0 :: vcPredAtom 1 ::
        x.graph.distinctVertices.map (fun v => vcPredAtom (v + 2))
      k := x.k + 1 }
  else
    { exog := [vcRelAtom 0 1]
      endog := [vcPredAtom 0, vcPredAtom 1]
      k := 0 }

private theorem vcToDestroy_isValid (x : VertexCoverInstance) :
    (vcToDestroy x).IsValid vcProg vcGoalAtom := by
  unfold vcToDestroy
  split_ifs
  · refine ⟨Finset.disjoint_left.mpr ?_, vcProg_entails_goal_iff.mpr ⟨0, 1, ?_, ?_, ?_⟩⟩
    · intro a ha hb
      simp only [List.mem_toFinset, List.mem_cons, List.mem_map] at ha hb
      rcases ha with rfl | ⟨e, _, rfl⟩
      · rcases hb with h | h | ⟨v, _, h⟩
        · exact vcRelAtom_ne_vcPredAtom 0 1 0 h
        · exact vcRelAtom_ne_vcPredAtom 0 1 1 h
        · exact vcRelAtom_ne_vcPredAtom 0 1 (v + 2) h.symm
      · rcases hb with h | h | ⟨v, _, h⟩
        · exact vcRelAtom_ne_vcPredAtom (e.1 + 2) (e.2 + 2) 0 h
        · exact vcRelAtom_ne_vcPredAtom (e.1 + 2) (e.2 + 2) 1 h
        · exact vcRelAtom_ne_vcPredAtom (e.1 + 2) (e.2 + 2) (v + 2) h.symm
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
  · refine ⟨Finset.disjoint_left.mpr ?_, vcProg_entails_goal_iff.mpr ⟨0, 1, ?_, ?_, ?_⟩⟩
    · intro a ha hb
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      subst ha
      rcases hb with h | h
      · exact vcRelAtom_ne_vcPredAtom 0 1 0 h
      · exact vcRelAtom_ne_vcPredAtom 0 1 1 h
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)

private theorem vcToDestroy_hasDestroyingDeletion_iff (x : VertexCoverInstance) :
    (vcToDestroy x).HasDestroyingDeletion vcProg vcGoalAtom ↔ x ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le]
  unfold vcToDestroy
  split_ifs with hk
  · set exL : List (EdbAtom vcSig ℕ) :=
      vcRelAtom 0 1 ::
        ((VertexCover.declaredEdges x.graph).filter (fun e => decide (e.1 ≠ e.2))).map
          (fun e => vcRelAtom (e.1 + 2) (e.2 + 2))
    set enL : List (EdbAtom vcSig ℕ) :=
      vcPredAtom 0 :: vcPredAtom 1 ::
        x.graph.distinctVertices.map (fun v => vcPredAtom (v + 2))
    have hmem_ex : ∀ a b : ℕ, vcRelAtom a b ∈ exL.toFinset ↔
        (a = 0 ∧ b = 1) ∨
          ∃ u v : ℕ, (u, v) ∈ x.graph.edges ∧ u ∈ x.graph.vertices ∧ v ∈ x.graph.vertices ∧
            u ≠ v ∧ a = u + 2 ∧ b = v + 2 := by
      intro a b
      simp only [exL, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_filter,
        VertexCover.mem_declaredEdges, decide_eq_true_eq, Prod.exists]
      constructor
      · rintro (h | ⟨u, v, ⟨⟨he, hu, hv⟩, huv⟩, heq⟩)
        · exact Or.inl (vcRelAtom_injective h)
        · have ⟨ha, hb⟩ := vcRelAtom_injective heq
          exact Or.inr ⟨u, v, he, hu, hv, huv, ha.symm, hb.symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨u, v, he, hu, hv, huv, rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨u, v, ⟨⟨he, hu, hv⟩, huv⟩, rfl⟩
    have hmem_en : ∀ v : ℕ, v ∈ x.graph.vertices → vcPredAtom (v + 2) ∈ enL.toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (Graph.mem_distinctVertices.mpr hv))))
    have hnotmem_rel_en : ∀ a b : ℕ, vcRelAtom a b ∉ enL.toFinset := by
      intro a b h
      simp only [enL, List.mem_toFinset, List.mem_cons, List.mem_map] at h
      rcases h with h | h | ⟨v, _, h⟩
      · exact vcRelAtom_ne_vcPredAtom a b 0 h
      · exact vcRelAtom_ne_vcPredAtom a b 1 h
      · exact vcRelAtom_ne_vcPredAtom a b (v + 2) h.symm
    have hnotmem_pred_ex : ∀ a : ℕ, vcPredAtom a ∉ exL.toFinset := by
      intro a h
      simp only [exL, List.mem_toFinset, List.mem_cons, List.mem_map] at h
      rcases h with h | ⟨e, _, h⟩
      · exact vcRelAtom_ne_vcPredAtom 0 1 a h.symm
      · exact vcRelAtom_ne_vcPredAtom (e.1 + 2) (e.2 + 2) a h
    constructor
    · rintro ⟨Δ, _, hΔcard, hnot⟩
      dsimp only at hΔcard hnot
      refine ⟨hk, ?_⟩
      let S : Finset ℕ :=
        x.graph.distinctVertices.toFinset.filter (fun v => vcPredAtom (v + 2) ∈ Δ)
      have h01 : vcPredAtom 0 ∈ Δ ∨ vcPredAtom 1 ∈ Δ := by
        by_contra h01
        push Not at h01
        apply hnot
        refine vcProg_entails_goal_iff.mpr ⟨0, 1, ?_, ?_, ?_⟩
        · exact Finset.mem_union_left _ ((hmem_ex 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨by simp [enL], h01.1⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨by simp [enL], h01.2⟩)
      have hSV : ∀ v ∈ S, v ∈ x.graph.vertices := by
        intro v hv
        have hmem := (Finset.mem_filter.mp hv).1
        exact Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hmem)
      have hcover : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
          x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S := by
        intro u hu v hv hadj
        rw [Graph.toSimpleGraph_adj] at hadj
        rcases hadj with ⟨huv, huv_e | hvu_e⟩
        · by_contra hnotS
          push Not at hnotS
          have huΔ : vcPredAtom (u + 2) ∉ Δ := by
            intro hmem
            exact hnotS.1 (Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hu), hmem⟩)
          have hvΔ : vcPredAtom (v + 2) ∉ Δ := by
            intro hmem
            exact hnotS.2 (Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hv), hmem⟩)
          apply hnot
          refine vcProg_entails_goal_iff.mpr ⟨u + 2, v + 2, ?_, ?_, ?_⟩
          · exact Finset.mem_union_left _
              ((hmem_ex _ _).mpr (Or.inr ⟨u, v, huv_e, hu, hv, huv, rfl, rfl⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem_en u hu, huΔ⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem_en v hv, hvΔ⟩)
        · by_contra hnotS
          push Not at hnotS
          have huΔ : vcPredAtom (u + 2) ∉ Δ := by
            intro hmem
            exact hnotS.1 (Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hu), hmem⟩)
          have hvΔ : vcPredAtom (v + 2) ∉ Δ := by
            intro hmem
            exact hnotS.2 (Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hv), hmem⟩)
          apply hnot
          refine vcProg_entails_goal_iff.mpr ⟨v + 2, u + 2, ?_, ?_, ?_⟩
          · exact Finset.mem_union_left _
              ((hmem_ex _ _).mpr (Or.inr ⟨v, u, hvu_e, hv, hu, huv.symm, rfl, rfl⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem_en v hv, hvΔ⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem_en u hu, huΔ⟩)
      have hcard : S.card ≤ x.k := by
        let img := S.image (fun v => vcPredAtom (v + 2))
        have hinj : Function.Injective (fun v : ℕ => vcPredAtom (v + 2)) := by
          intro v₁ v₂ hv
          have := vcPredAtom_injective hv
          omega
        have himg_card : img.card = S.card := Finset.card_image_of_injective S hinj
        have himg_sub : img ⊆ Δ := by
          intro a ha
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp hv).2
        rcases h01 with h0 | h1
        · have h0not : vcPredAtom 0 ∉ img := by
            intro hmem
            obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
            have := vcPredAtom_injective hv
            omega
          have hsub : insert (vcPredAtom 0) img ⊆ Δ := Finset.insert_subset h0 himg_sub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem h0not, himg_card] at hle
          omega
        · have h1not : vcPredAtom 1 ∉ img := by
            intro hmem
            obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
            have := vcPredAtom_injective hv
            omega
          have hsub : insert (vcPredAtom 1) img ⊆ Δ := Finset.insert_subset h1 himg_sub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem h1not, himg_card] at hle
          omega
      exact ⟨S, hSV, hcover, hcard⟩
    · rintro ⟨_, S, hSV, hcover, hScard⟩
      let Δ : Database vcSig ℕ :=
        insert (vcPredAtom 0) (S.image (fun v => vcPredAtom (v + 2)))
      refine ⟨Δ, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | hmem
        · simp [enL]
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hmem
          exact hmem_en v (hSV v hv)
      · calc Δ.card ≤ (S.image (fun v => vcPredAtom (v + 2))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ x.k + 1 := Nat.add_le_add_right hScard 1
      · intro hent
        obtain ⟨a, b, hrel, hpa, hpb⟩ := vcProg_entails_goal_iff.mp hent
        have hrel_ex : vcRelAtom a b ∈ exL.toFinset := by
          rcases Finset.mem_union.mp hrel with h | h
          · exact h
          · exact False.elim (hnotmem_rel_en a b (Finset.mem_sdiff.mp h).1)
        have hpa_notΔ : vcPredAtom a ∉ Δ := by
          rcases Finset.mem_union.mp hpa with h | h
          · exact False.elim (hnotmem_pred_ex a h)
          · exact (Finset.mem_sdiff.mp h).2
        have hpb_notΔ : vcPredAtom b ∉ Δ := by
          rcases Finset.mem_union.mp hpb with h | h
          · exact False.elim (hnotmem_pred_ex b h)
          · exact (Finset.mem_sdiff.mp h).2
        rcases (hmem_ex a b).mp hrel_ex with ⟨rfl, rfl⟩ | ⟨u, v, he, hu, hv, huv, rfl, rfl⟩
        · exact hpa_notΔ (Finset.mem_insert_self _ _)
        · have hadj : x.graph.toSimpleGraph.Adj u v :=
            Graph.toSimpleGraph_adj.mpr ⟨huv, Or.inl he⟩
          rcases hcover u hu v hv hadj with huS | hvS
          · exact hpa_notΔ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huS))
          · exact hpb_notΔ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hvS))
  · constructor
    · rintro ⟨Δ, _, hΔcard, hnot⟩
      dsimp only at hΔcard hnot
      have hΔ : Δ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hΔcard)
      subst hΔ
      exfalso
      apply hnot
      refine vcProg_entails_goal_iff.mpr ⟨0, 1, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
    · rintro ⟨hle, _⟩
      exact False.elim (hk hle)

/-- `vcToDestroy` maps yes-instances of `VertexCover` to yes-instances of
`Destroy(vcProg, vcGoalAtom)`. -/
theorem vcToDestroy_mapsTo_yes :
    Set.MapsTo vcToDestroy VertexCover (destroyPromiseProblem vcProg vcGoalAtom).yes :=
  fun x hx => ⟨vcToDestroy_isValid x, (vcToDestroy_hasDestroyingDeletion_iff x).mpr hx⟩

/-- `vcToDestroy` maps no-instances of `VertexCover` to no-instances of
`Destroy(vcProg, vcGoalAtom)`. -/
theorem vcToDestroy_mapsTo_no :
    Set.MapsTo vcToDestroy VertexCoverᶜ (destroyPromiseProblem vcProg vcGoalAtom).no :=
  fun x hx => ⟨vcToDestroy_isValid x, fun h => hx ((vcToDestroy_hasDestroyingDeletion_iff x).mp h)⟩

/-- `vcToDestroy` is computable in polynomial time over the binary encodings
`encVertexCoverInstance` and `encDestroyInput encVcEdbAtom`. -/
theorem computableInPolyTime_vcToDestroy :
    ComputableInPolyTime vcToDestroy encVertexCoverInstance (encDestroyInput encVcEdbAtom) := by
  have hx_graph : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime id'
  have hx_k : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime id'
  have hdist : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hx_graph
  have hrel_atom : ComputableInPolyTime (fun p : ℕ × ℕ => vcRelAtom p.1 p.2)
      (encPair encNat encNat) encVcEdbAtom :=
    (ComputableInPolyTime.of_eq (f := fun s : (ℕ × ℕ) ⊕ ℕ =>
        match s with | .inl p => vcRelAtom p.1 p.2 | .inr a => vcPredAtom a)
      (encIn := encSum (encPair encNat encNat) encNat) (encOut := encVcEdbAtom)
      (fun s => by cases s <;> rfl)).comp (sumInl (encPair encNat encNat) encNat)
  have hpred_atom : ComputableInPolyTime vcPredAtom encNat encVcEdbAtom :=
    (ComputableInPolyTime.of_eq (f := fun s : (ℕ × ℕ) ⊕ ℕ =>
        match s with | .inl p => vcRelAtom p.1 p.2 | .inr a => vcPredAtom a)
      (encIn := encSum (encPair encNat encNat) encNat) (encOut := encVcEdbAtom)
      (fun s => by cases s <;> rfl)).comp (sumInr (encPair encNat encNat) encNat)
  have hmk : ComputableInPolyTime
      (fun t : List (EdbAtom vcSig ℕ) × List (EdbAtom vcSig ℕ) × ℕ =>
        DestroyInput.mk t.1 t.2.1 t.2.2)
      (encPair (encList encVcEdbAtom) (encPair (encList encVcEdbAtom) encNat))
      (encDestroyInput encVcEdbAtom) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length encNat).comp hdist
  have hmin : ComputableInPolyTime
      (fun x : VertexCoverInstance => min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' hn hx_k
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (min x.graph.distinctVertices.length x.k = x.k))
      encVertexCoverInstance encBool :=
    (unary_to_binary.comp hmin).decide_eq' hx_k
  have hfilt : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (VertexCover.declaredEdges x.graph).filter (fun e => decide (e.1 ≠ e.2)))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    have hpred : ComputableInPolyTime (fun e : ℕ × ℕ => decide (e.1 ≠ e.2))
        (encPair encNat encNat) encBool :=
      decide_ne (fst encNat encNat) (snd encNat encNat)
    exact (ComputableInPolyTime.filter hpred).comp
      (VertexCover.computableInPolyTime_declaredEdges.comp hx_graph)
  have hshiftEdge : ComputableInPolyTime (fun e : ℕ × ℕ => vcRelAtom (e.1 + 2) (e.2 + 2))
      (encPair encNat encNat) encVcEdbAtom := by
    have h1 : ComputableInPolyTime (fun e : ℕ × ℕ => e.1 + 2) (encPair encNat encNat) encNat :=
      binary_add' (fst encNat encNat) (const 2)
    have h2 : ComputableInPolyTime (fun e : ℕ × ℕ => e.2 + 2) (encPair encNat encNat) encNat :=
      binary_add' (snd encNat encNat) (const 2)
    exact hrel_atom.comp (h1.prod h2)
  have hexog : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        vcRelAtom 0 1 ::
          ((VertexCover.declaredEdges x.graph).filter (fun e => decide (e.1 ≠ e.2))).map
            (fun e => vcRelAtom (e.1 + 2) (e.2 + 2)))
      encVertexCoverInstance (encList encVcEdbAtom) :=
    (cons encVcEdbAtom).comp ((const (vcRelAtom 0 1)).prod
      ((ComputableInPolyTime.map hshiftEdge).comp hfilt))
  have hshiftVert : ComputableInPolyTime (fun v : ℕ => vcPredAtom (v + 2)) encNat encVcEdbAtom :=
    hpred_atom.comp (binary_add' id' (const 2))
  have hendog : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        vcPredAtom 0 :: vcPredAtom 1 ::
          x.graph.distinctVertices.map (fun v => vcPredAtom (v + 2)))
      encVertexCoverInstance (encList encVcEdbAtom) :=
    (cons encVcEdbAtom).comp ((const (vcPredAtom 0)).prod
      ((cons encVcEdbAtom).comp ((const (vcPredAtom 1)).prod
        ((ComputableInPolyTime.map hshiftVert).comp hdist))))
  have hk1 : ComputableInPolyTime (fun x : VertexCoverInstance => x.k + 1)
      encVertexCoverInstance encNat :=
    binary_add' hx_k (const 1)
  have htrue : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        ({ exog := vcRelAtom 0 1 ::
            ((VertexCover.declaredEdges x.graph).filter (fun e => decide (e.1 ≠ e.2))).map
              (fun e => vcRelAtom (e.1 + 2) (e.2 + 2))
           endog := vcPredAtom 0 :: vcPredAtom 1 ::
            x.graph.distinctVertices.map (fun v => vcPredAtom (v + 2))
           k := x.k + 1 } : DestroyInput vcSig ℕ))
      encVertexCoverInstance (encDestroyInput encVcEdbAtom) :=
    hmk.comp (hexog.prod (hendog.prod hk1))
  have hfalse : ComputableInPolyTime
      (fun _ : VertexCoverInstance =>
        ({ exog := [vcRelAtom 0 1]
           endog := [vcPredAtom 0, vcPredAtom 1]
           k := 0 } : DestroyInput vcSig ℕ))
      encVertexCoverInstance (encDestroyInput encVcEdbAtom) :=
    const _
  have hfn : vcToDestroy = fun x : VertexCoverInstance =>
      if decide (min x.graph.distinctVertices.length x.k = x.k) then
        { exog := vcRelAtom 0 1 ::
            ((VertexCover.declaredEdges x.graph).filter (fun e => decide (e.1 ≠ e.2))).map
              (fun e => vcRelAtom (e.1 + 2) (e.2 + 2))
          endog := vcPredAtom 0 :: vcPredAtom 1 ::
            x.graph.distinctVertices.map (fun v => vcPredAtom (v + 2))
          k := x.k + 1 }
      else
        { exog := [vcRelAtom 0 1]
          endog := [vcPredAtom 0, vcPredAtom 1]
          k := 0 } := by
    funext x
    simp only [vcToDestroy, Graph.length_distinctVertices, min_eq_right_iff, Bool.decide_iff]
  rw [hfn]
  exact ComputableInPolyTime.ite hcond htrue hfalse

/-- `VertexCover` reduces in polynomial time to the promise problem
`Destroy(vcProg, vcGoalAtom)`. -/
theorem polyTimeReducible_vertexCover_destroy :
    PromiseProblem.PolyTimeReducible encVertexCoverInstance (encDestroyInput encVcEdbAtom)
      (PromiseProblem.ofSet VertexCover) (destroyPromiseProblem vcProg vcGoalAtom) :=
  ⟨vcToDestroy, computableInPolyTime_vcToDestroy, vcToDestroy_mapsTo_yes, vcToDestroy_mapsTo_no⟩

/-- **Proposition `prop:nphard` (promise problem form, `main.tex:625-637`)**:
for the fixed positive nonrecursive program `vcProg` and fixed nullary Boolean goal atom
`vcGoalAtom`, the promise problem `Destroy(vcProg, vcGoalAtom)` is NP-hard in data complexity. -/
theorem prop_nphard_promise :
    PromiseProblem.NPHard (encDestroyInput encVcEdbAtom)
      (destroyPromiseProblem vcProg vcGoalAtom) :=
  (PromiseProblem.npHard_ofSet_iff.mpr VertexCover_npHard).trans
    polyTimeReducible_vertexCover_destroy

/-- **Proposition `prop:nphard` (`main.tex:625-637`)**:
there exist a fixed positive nonrecursive Datalog program `P` and a fixed Boolean (nullary)
intensional atom `A₀` such that `Destroy(P, A₀)` is NP-hard in data complexity (both as a promise
problem and as the decision language of its yes-instances). -/
theorem prop_nphard :
    ∃ (Sig : Signature.{0, 0}) (Var : Type) (P : Program Sig Var ℕ) (A₀ : IdbAtom Sig ℕ)
      (encEdb : EdbAtom Sig ℕ ↪ List Bool),
      IsNonrecursive P ∧
      Sig.idbArity A₀.pred = 0 ∧
      PromiseProblem.NPHard (encDestroyInput encEdb) (destroyPromiseProblem P A₀) ∧
      NPHard (encDestroyInput encEdb) (destroyPromiseProblem P A₀).yes := by
  refine ⟨vcSig, Fin 2, vcProg, vcGoalAtom, encVcEdbAtom,
    vcProg_isNonrecursive, vcGoalAtom_nullary, prop_nphard_promise, ?_⟩
  exact prop_nphard_promise.npHard_of_subset Set.Subset.rfl
    (destroyPromiseProblem vcProg vcGoalAtom).disjoint

end Papers.arxiv_2607_16443
