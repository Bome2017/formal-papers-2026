module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwook Kim, "The Cross-Domain State
   Preservation Functor: A Mechanized Theory of Regulatory State Synchronization in
   Isabelle/HOL", arXiv:2604.03844, https://arxiv.org/abs/2604.03844. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Cross-Domain State Preservation Locale Hierarchy

This module formalizes Section 4.1 (`State_Preservation.thy`) of Jinwook Kim's paper
*The Cross-Domain State Preservation Functor: A Mechanized Theory of Regulatory State
Synchronization in Isabelle/HOL* (`arXiv:2604.03844`, compiled `main.tex:406-573`).

## Main definitions

* `Papers.arxiv_2604_03844.StateMachine`: deterministic partial state machine with finite state
  and action sets and absorbing terminal states (`state_machine`, `main.tex:444-459`), together
  with sequential action execution `StateMachine.applyActions` and a deterministic `Cslib.LTS`
  bridge `StateMachine.toLTS`.
* `Papers.arxiv_2604_03844.StatePreservation`: structure-preserving morphism between state
  machines satisfying naturality (`state_preservation`, `main.tex:468-482`).
* `Papers.arxiv_2604_03844.SymmetricStatePreservation`: bidirectional state preservation with
  roundtrip inverse guarantees (`symmetric_state_preservation`, `main.tex:507-513`).
* `Papers.arxiv_2604_03844.MultiDomainPreservation`: multi-domain synchronization framework over
  an arbitrary finite domain set (`multi_domain_preservation`, `main.tex:529-540`), together with
  `MultiDomainPreservation.connectedDomains` and `MultiDomainPreservation.syncAll`.

## Main results

* `Papers.arxiv_2604_03844.StatePreservation.sequential_preservation`
  (`thm:sequential`, `main.tex:486-498`): valid action sequences commute with `stateMap` and
  `actionMap`.
* `Papers.arxiv_2604_03844.StatePreservation.sequential_preservation_none`
  (`main.tex:431, 500`): invalid action sequences are preserved as `none`.
* `Papers.arxiv_2604_03844.SymmetricStatePreservation.stateMap_injective`
  (`main.tex:518-522`): roundtrip guarantees imply injectivity of `stateMap` on `source.states`.
* `Papers.arxiv_2604_03844.MultiDomainPreservation.cross_domain_consistency`
  (`thm:consistency`, `main.tex:544-558`): after `syncAll`, every connected domain agrees on the
  updated state.
* `Papers.arxiv_2604_03844.MultiDomainPreservation.sync_isolation`
  (`thm:isolation`, `main.tex:560-571`): `syncAll` on one asset leaves all other assets unchanged.
-/

public section

namespace Papers.arxiv_2604_03844

universe u v w x

/-- Deterministic partial state machine with finite state and action sets and absorbing terminal
states, formalizing Isabelle locale `state_machine` (`main.tex:444-459`). -/
@[ext]
structure StateMachine (S : Type u) (A : Type v) where
  /-- Set of valid states. -/
  states : Set S
  /-- Set of valid actions. -/
  actions : Set A
  /-- Deterministic partial transition function `δ : S × A → Option S`. -/
  transition : S → A → Option S
  /-- Set of terminal (absorbing) states. -/
  terminal : Set S
  /-- The state set is finite. -/
  finite_states : states.Finite
  /-- The action set is finite. -/
  finite_actions : actions.Finite
  /-- Every terminal state belongs to `states`. -/
  terminal_subset : terminal ⊆ states
  /-- Terminal states admit no valid transitions under valid actions. -/
  terminal_absorbing : ∀ {s a}, s ∈ terminal → a ∈ actions → transition s a = none
  /-- Valid transitions from valid states remain in `states`. -/
  transition_closed :
    ∀ {s a s'}, s ∈ states → a ∈ actions → transition s a = some s' → s' ∈ states
  /-- States outside `states` admit no transitions. -/
  transition_domain : ∀ {s a}, s ∉ states → transition s a = none

namespace StateMachine

variable {S : Type u} {A : Type v}

/-- Sequential application of a list of actions to a state (`apply_actions`,
`main.tex:430, 461, 495`). -/
def applyActions (sm : StateMachine S A) : S → List A → Option S
  | s, [] => some s
  | s, a :: as =>
    match sm.transition s a with
    | none => none
    | some s' => sm.applyActions s' as

/-- Applying the empty action sequence returns the starting state. -/
@[simp]
theorem applyActions_nil (sm : StateMachine S A) (s : S) :
    sm.applyActions s [] = some s := by
  rfl

/-- Applying a nonempty action sequence `a :: as` steps by `a` and recurses on `as`. -/
@[simp]
theorem applyActions_cons (sm : StateMachine S A) (s : S) (a : A) (as : List A) :
    sm.applyActions s (a :: as) = (sm.transition s a).bind fun s' ↦ sm.applyActions s' as := by
  cases h : sm.transition s a <;> simp [applyActions, h]

/-- Sequential action execution distributes over list concatenation via `Option.bind`. -/
theorem applyActions_append (sm : StateMachine S A) (s : S) (as bs : List A) :
    sm.applyActions s (as ++ bs) =
      (sm.applyActions s as).bind fun s' ↦ sm.applyActions s' bs := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, applyActions_cons]
    cases sm.transition s a with
    | none => rfl
    | some s₁ => exact ih s₁

/-- Valid action sequences starting in `sm.states` produce states in `sm.states`. -/
theorem applyActions_closed (sm : StateMachine S A) {s s' : S} {as : List A}
    (hs : s ∈ sm.states) (has : ∀ a ∈ as, a ∈ sm.actions)
    (happly : sm.applyActions s as = some s') :
    s' ∈ sm.states := by
  induction as generalizing s with
  | nil =>
    simp only [applyActions_nil, Option.some.injEq] at happly
    exact happly ▸ hs
  | cons a as ih =>
    simp only [applyActions_cons] at happly
    cases htr : sm.transition s a with
    | none => simp [htr] at happly
    | some s₁ =>
      simp only [htr, Option.bind_some] at happly
      have ha : a ∈ sm.actions := has a (List.mem_cons_self ..)
      have hs₁ : s₁ ∈ sm.states := sm.transition_closed hs ha htr
      exact ih hs₁ (fun b hb ↦ has b (List.mem_cons_of_mem a hb)) happly

/-- Terminal states absorb every nonempty sequence of valid actions
(`terminal_absorbing` for sequences, `main.tex:430, 461`). -/
theorem applyActions_terminal_absorbing (sm : StateMachine S A) {s : S} {as : List A}
    (hterm : s ∈ sm.terminal) (hne : as ≠ []) (has : ∀ a ∈ as, a ∈ sm.actions) :
    sm.applyActions s as = none := by
  cases as with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have ha : a ∈ sm.actions := has a (List.mem_cons_self ..)
    simp only [applyActions_cons, sm.terminal_absorbing hterm ha, Option.bind_none]

/-- Canonical `Cslib.LTS` view of a `StateMachine` with transition relation
`sm.transition s a = some s'`. -/
def toLTS (sm : StateMachine S A) : Cslib.LTS S A where
  Tr s a s' := sm.transition s a = some s'

/-- Transition relation of `sm.toLTS`. -/
@[simp]
theorem toLTS_Tr (sm : StateMachine S A) (s : S) (a : A) (s' : S) :
    sm.toLTS.Tr s a s' ↔ sm.transition s a = some s' := by
  rfl

/-- The `Cslib.LTS` induced by a `StateMachine` is deterministic. -/
theorem toLTS_deterministic (sm : StateMachine S A) : sm.toLTS.Deterministic where
  deterministic _ _ _ _ h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)

/-- Multi-step transitions in `sm.toLTS` correspond 1-to-1 with `sm.applyActions`. -/
theorem toLTS_mTr_iff_applyActions (sm : StateMachine S A) (s s' : S) (as : List A) :
    sm.toLTS.MTr s as s' ↔ sm.applyActions s as = some s' := by
  induction as generalizing s with
  | nil =>
    simp [Cslib.LTS.MTr.nil_iff]
  | cons a rest ih =>
    rw [Cslib.LTS.MTr.cons_iff, applyActions_cons]
    constructor
    · rintro ⟨s₁, htr, hmtr⟩
      rw [toLTS_Tr] at htr
      rw [htr, Option.bind_some]
      exact (ih s₁).mp hmtr
    · intro h
      cases htr : sm.transition s a with
      | none => simp [htr] at h
      | some s₁ =>
        simp only [htr, Option.bind_some] at h
        exact ⟨s₁, htr, (ih s₁).mpr h⟩

end StateMachine

/-- Structure-preserving morphism between two state machines satisfying naturality for both
successful and failed transitions, formalizing Isabelle locale `state_preservation`
(`main.tex:468-482`). -/
@[ext]
structure StatePreservation (S : Type u) (A : Type v) (T : Type w) (B : Type x) where
  /-- Source state machine. -/
  source : StateMachine S A
  /-- Target state machine. -/
  target : StateMachine T B
  /-- Map from source states to target states. -/
  stateMap : S → T
  /-- Map from source actions to target actions. -/
  actionMap : A → B
  /-- Naturality for valid transitions: transitions commute with `stateMap` and `actionMap`. -/
  naturality :
    ∀ {s a s'}, s ∈ source.states → a ∈ source.actions →
      source.transition s a = some s' →
      target.transition (stateMap s) (actionMap a) = some (stateMap s')
  /-- Naturality for invalid transitions: undefined transitions map to undefined transitions. -/
  naturality_none :
    ∀ {s a}, s ∈ source.states → a ∈ source.actions →
      source.transition s a = none →
      target.transition (stateMap s) (actionMap a) = none

namespace StatePreservation

variable {S : Type u} {A : Type v} {T : Type w} {B : Type x}

/-- Theorem 4.1 (`thm:sequential`, `sequential_preservation`, `main.tex:486-498`):
if an action sequence is valid at the source, the mapped sequence is valid at the target with
the mapped final state. -/
theorem sequential_preservation (sp : StatePreservation S A T B)
    {s s' : S} {as : List A}
    (hs : s ∈ sp.source.states)
    (has : ∀ a ∈ as, a ∈ sp.source.actions)
    (happly : sp.source.applyActions s as = some s') :
    sp.target.applyActions (sp.stateMap s) (as.map sp.actionMap) = some (sp.stateMap s') := by
  induction as generalizing s with
  | nil =>
    simp only [StateMachine.applyActions_nil, Option.some.injEq] at happly
    simp [happly]
  | cons a rest ih =>
    simp only [StateMachine.applyActions_cons] at happly
    cases htr : sp.source.transition s a with
    | none => simp [htr] at happly
    | some s₁ =>
      simp only [htr, Option.bind_some] at happly
      have ha : a ∈ sp.source.actions := has a (List.mem_cons_self ..)
      have hs₁ : s₁ ∈ sp.source.states := sp.source.transition_closed hs ha htr
      have httr : sp.target.transition (sp.stateMap s) (sp.actionMap a) = some (sp.stateMap s₁) :=
        sp.naturality hs ha htr
      simp only [List.map_cons, StateMachine.applyActions_cons, httr, Option.bind_some]
      exact ih hs₁ (fun b hb ↦ has b (List.mem_cons_of_mem a hb)) happly

/-- Failure preservation (`sequential_preservation_none`, `main.tex:431, 500`):
if an action sequence fails at the source from a valid state, the mapped sequence also fails at
the target. -/
theorem sequential_preservation_none (sp : StatePreservation S A T B)
    {s : S} {as : List A}
    (hs : s ∈ sp.source.states)
    (has : ∀ a ∈ as, a ∈ sp.source.actions)
    (happly : sp.source.applyActions s as = none) :
    sp.target.applyActions (sp.stateMap s) (as.map sp.actionMap) = none := by
  induction as generalizing s with
  | nil => simp at happly
  | cons a rest ih =>
    have ha : a ∈ sp.source.actions := has a (List.mem_cons_self ..)
    simp only [StateMachine.applyActions_cons] at happly
    cases htr : sp.source.transition s a with
    | none =>
      have httr : sp.target.transition (sp.stateMap s) (sp.actionMap a) = none :=
        sp.naturality_none hs ha htr
      simp only [List.map_cons, StateMachine.applyActions_cons, httr, Option.bind_none]
    | some s₁ =>
      simp only [htr, Option.bind_some] at happly
      have hs₁ : s₁ ∈ sp.source.states := sp.source.transition_closed hs ha htr
      have httr : sp.target.transition (sp.stateMap s) (sp.actionMap a) = some (sp.stateMap s₁) :=
        sp.naturality hs ha htr
      simp only [List.map_cons, StateMachine.applyActions_cons, httr, Option.bind_some]
      exact ih hs₁ (fun b hb ↦ has b (List.mem_cons_of_mem a hb)) happly

/-- Identity state-preservation morphism on any `StateMachine`. -/
def id (sm : StateMachine S A) : StatePreservation S A S A where
  source := sm
  target := sm
  stateMap := _root_.id
  actionMap := _root_.id
  naturality _ _ h := h
  naturality_none _ _ h := h

@[simp]
theorem id_source (sm : StateMachine S A) : (StatePreservation.id sm).source = sm := by rfl

@[simp]
theorem id_target (sm : StateMachine S A) : (StatePreservation.id sm).target = sm := by rfl

@[simp]
theorem id_stateMap (sm : StateMachine S A) (s : S) :
    (StatePreservation.id sm).stateMap s = s := by rfl

@[simp]
theorem id_actionMap (sm : StateMachine S A) (a : A) :
    (StatePreservation.id sm).actionMap a = a := by rfl

/-- Composition of state-preservation morphisms when the first preserves state and action
membership. -/
def comp {U : Type*} {C : Type*}
    (sp₁ : StatePreservation S A T B) (sp₂ : StatePreservation T B U C)
    (hm : sp₁.target = sp₂.source)
    (hstates : ∀ {s}, s ∈ sp₁.source.states → sp₁.stateMap s ∈ sp₂.source.states)
    (hactions :
      ∀ {a}, a ∈ sp₁.source.actions → sp₁.actionMap a ∈ sp₂.source.actions) :
    StatePreservation S A U C where
  source := sp₁.source
  target := sp₂.target
  stateMap := sp₂.stateMap ∘ sp₁.stateMap
  actionMap := sp₂.actionMap ∘ sp₁.actionMap
  naturality hs ha htr := by
    have h₁ := sp₁.naturality hs ha htr
    rw [hm] at h₁
    exact sp₂.naturality (hstates hs) (hactions ha) h₁
  naturality_none hs ha htr := by
    have h₁ := sp₁.naturality_none hs ha htr
    rw [hm] at h₁
    exact sp₂.naturality_none (hstates hs) (hactions ha) h₁

end StatePreservation

/-- Bidirectional state preservation with forward and backward naturality and roundtrip inverse
guarantees, formalizing Isabelle locale `symmetric_state_preservation` (`main.tex:507-513`). -/
@[ext]
structure SymmetricStatePreservation (S : Type u) (A : Type v) (T : Type w) (B : Type x) where
  /-- Source state machine. -/
  source : StateMachine S A
  /-- Target state machine. -/
  target : StateMachine T B
  /-- Forward state map. -/
  stateMap : S → T
  /-- Forward action map. -/
  actionMap : A → B
  /-- Inverse state map. -/
  stateMapInv : T → S
  /-- Inverse action map. -/
  actionMapInv : B → A
  /-- Forward naturality for valid transitions. -/
  forward_naturality :
    ∀ {s a s'}, s ∈ source.states → a ∈ source.actions →
      source.transition s a = some s' →
      target.transition (stateMap s) (actionMap a) = some (stateMap s')
  /-- Forward naturality for invalid transitions. -/
  forward_naturality_none :
    ∀ {s a}, s ∈ source.states → a ∈ source.actions →
      source.transition s a = none →
      target.transition (stateMap s) (actionMap a) = none
  /-- Backward naturality for valid transitions. -/
  backward_naturality :
    ∀ {t b t'}, t ∈ target.states → b ∈ target.actions →
      target.transition t b = some t' →
      source.transition (stateMapInv t) (actionMapInv b) = some (stateMapInv t')
  /-- Backward naturality for invalid transitions. -/
  backward_naturality_none :
    ∀ {t b}, t ∈ target.states → b ∈ target.actions →
      target.transition t b = none →
      source.transition (stateMapInv t) (actionMapInv b) = none
  /-- Roundtrip identity on source states. -/
  roundtrip_state_src : ∀ {s}, s ∈ source.states → stateMapInv (stateMap s) = s
  /-- Roundtrip identity on target states. -/
  roundtrip_state_tgt : ∀ {t}, t ∈ target.states → stateMap (stateMapInv t) = t

namespace SymmetricStatePreservation

variable {S : Type u} {A : Type v} {T : Type w} {B : Type x}

/-- Forward `StatePreservation` morphism extracted from a `SymmetricStatePreservation`. -/
def forward (ssp : SymmetricStatePreservation S A T B) : StatePreservation S A T B where
  source := ssp.source
  target := ssp.target
  stateMap := ssp.stateMap
  actionMap := ssp.actionMap
  naturality := ssp.forward_naturality
  naturality_none := ssp.forward_naturality_none

@[simp]
theorem forward_source (ssp : SymmetricStatePreservation S A T B) :
    ssp.forward.source = ssp.source := by rfl

@[simp]
theorem forward_target (ssp : SymmetricStatePreservation S A T B) :
    ssp.forward.target = ssp.target := by rfl

@[simp]
theorem forward_stateMap (ssp : SymmetricStatePreservation S A T B) (s : S) :
    ssp.forward.stateMap s = ssp.stateMap s := by rfl

@[simp]
theorem forward_actionMap (ssp : SymmetricStatePreservation S A T B) (a : A) :
    ssp.forward.actionMap a = ssp.actionMap a := by rfl

/-- Backward `StatePreservation` morphism extracted from a `SymmetricStatePreservation`. -/
def backward (ssp : SymmetricStatePreservation S A T B) : StatePreservation T B S A where
  source := ssp.target
  target := ssp.source
  stateMap := ssp.stateMapInv
  actionMap := ssp.actionMapInv
  naturality := ssp.backward_naturality
  naturality_none := ssp.backward_naturality_none

@[simp]
theorem backward_source (ssp : SymmetricStatePreservation S A T B) :
    ssp.backward.source = ssp.target := by rfl

@[simp]
theorem backward_target (ssp : SymmetricStatePreservation S A T B) :
    ssp.backward.target = ssp.source := by rfl

@[simp]
theorem backward_stateMap (ssp : SymmetricStatePreservation S A T B) (t : T) :
    ssp.backward.stateMap t = ssp.stateMapInv t := by rfl

@[simp]
theorem backward_actionMap (ssp : SymmetricStatePreservation S A T B) (b : B) :
    ssp.backward.actionMap b = ssp.actionMapInv b := by rfl

/-- Lemma `state_map_injective` (`main.tex:518-522`): `stateMap` is injective on
`source.states`, ensuring no information loss during synchronization. -/
theorem stateMap_injective (ssp : SymmetricStatePreservation S A T B)
    {s₁ s₂ : S} (hs₁ : s₁ ∈ ssp.source.states) (hs₂ : s₂ ∈ ssp.source.states)
    (heq : ssp.stateMap s₁ = ssp.stateMap s₂) : s₁ = s₂ :=
  calc
    s₁ = ssp.stateMapInv (ssp.stateMap s₁) := (ssp.roundtrip_state_src hs₁).symm
    _ = ssp.stateMapInv (ssp.stateMap s₂) := by rw [heq]
    _ = s₂ := ssp.roundtrip_state_src hs₂

/-- Symmetric injectivity of `stateMapInv` on `target.states`. -/
theorem stateMapInv_injective (ssp : SymmetricStatePreservation S A T B)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ ssp.target.states) (ht₂ : t₂ ∈ ssp.target.states)
    (heq : ssp.stateMapInv t₁ = ssp.stateMapInv t₂) : t₁ = t₂ :=
  calc
    t₁ = ssp.stateMap (ssp.stateMapInv t₁) := (ssp.roundtrip_state_tgt ht₁).symm
    _ = ssp.stateMap (ssp.stateMapInv t₂) := by rw [heq]
    _ = t₂ := ssp.roundtrip_state_tgt ht₂

/-- Roundtrip sequential preservation: executing a valid source sequence forward and mapping the
resulting target state back recovers the exact source final state. -/
theorem roundtrip_sequential_preservation (ssp : SymmetricStatePreservation S A T B)
    {s s' : S} {as : List A}
    (hs : s ∈ ssp.source.states) (has : ∀ a ∈ as, a ∈ ssp.source.actions)
    (happly : ssp.source.applyActions s as = some s') :
    (ssp.target.applyActions (ssp.stateMap s) (as.map ssp.actionMap)).map ssp.stateMapInv =
      some s' := by
  have hf := ssp.forward.sequential_preservation hs has happly
  have hf' : ssp.target.applyActions (ssp.stateMap s) (as.map ssp.actionMap) =
      some (ssp.stateMap s') := by
    simpa [forward] using hf
  have hs' : s' ∈ ssp.source.states := ssp.source.applyActions_closed hs has happly
  rw [hf', Option.map_some, ssp.roundtrip_state_src hs']

end SymmetricStatePreservation

/-- Multi-domain synchronization framework over an arbitrary finite domain set sharing a common
abstract state machine, formalizing Isabelle locale `multi_domain_preservation`
(`main.tex:529-540`). -/
@[ext]
structure MultiDomainPreservation (D : Type u) (Id : Type v) (S : Type w) (A : Type x) where
  /-- Finite set of participating domains. -/
  domains : Set D
  /-- Shared abstract state machine. -/
  machine : StateMachine S A
  /-- Initial per-domain asset state assignment. -/
  domainState : D → Id → Option S
  /-- The set of participating domains is finite. -/
  fin_domains : domains.Finite
  /-- Initial cross-domain consistency: all participating domains holding an asset agree on its
  state. -/
  consistent_init :
    ∀ {d₁ d₂ aid s₁ s₂}, d₁ ∈ domains → d₂ ∈ domains →
      domainState d₁ aid = some s₁ → domainState d₂ aid = some s₂ → s₁ = s₂

namespace MultiDomainPreservation

variable {D : Type u} {Id : Type v} {S : Type w} {A : Type x}

/-- Set of participating domains in `mdp.domains` holding asset `aid` under domain-state map `ds`
(`connected_domains`, `main.tex:556`). -/
def connectedDomains (mdp : MultiDomainPreservation D Id S A)
    (ds : D → Id → Option S) (aid : Id) : Set D :=
  {d ∈ mdp.domains | (ds d aid).isSome}

/-- Membership characterization for `connectedDomains`. -/
theorem mem_connectedDomains_iff (mdp : MultiDomainPreservation D Id S A)
    {ds : D → Id → Option S} {aid : Id} {d : D} :
    d ∈ mdp.connectedDomains ds aid ↔ d ∈ mdp.domains ∧ (ds d aid).isSome := Iff.rfl

/-- Atomic multi-domain synchronization (`sync_all`, `main.tex:546, 554-555, 567-568`):
validates that `source ∈ mdp.domains`, reads `ds source aid = some s`, computes
`mdp.machine.transition s action = some s'`, and updates every connected domain's entry for `aid`
to `some s'` while leaving all other domains and assets unchanged. -/
noncomputable def syncAll (mdp : MultiDomainPreservation D Id S A)
    (source : D) (action : A) (aid : Id)
    (ds : D → Id → Option S) : Option (D → Id → Option S) :=
  @ite _ (source ∈ mdp.domains) (Classical.propDecidable _)
    (match ds source aid with
      | none => none
      | some s =>
        match mdp.machine.transition s action with
        | none => none
        | some s' =>
          some fun d a ↦
            @ite _ (d ∈ mdp.connectedDomains ds aid ∧ a = aid) (Classical.propDecidable _)
              (some s') (ds d a))
    none

/-- If `syncAll` succeeds, then the source domain belongs to `mdp.domains`. -/
theorem syncAll_source_mem (mdp : MultiDomainPreservation D Id S A)
    {source : D} {action : A} {aid : Id} {ds ds' : D → Id → Option S}
    (hsync : mdp.syncAll source action aid ds = some ds') :
    source ∈ mdp.domains := by
  classical
  by_contra h
  simp [syncAll, h] at hsync

/-- Existence characterization for `syncAll`: if `source ∈ mdp.domains`, `ds source aid = some s`,
and `mdp.machine.transition s action = some s'`, then `syncAll` succeeds. -/
theorem syncAll_eq_some (mdp : MultiDomainPreservation D Id S A)
    {source : D} {action : A} {aid : Id} {s s' : S} {ds : D → Id → Option S}
    (hsrc : source ∈ mdp.domains) (hcur : ds source aid = some s)
    (htrans : mdp.machine.transition s action = some s') :
    ∃ ds', mdp.syncAll source action aid ds = some ds' := by
  classical
  simp only [syncAll, hsrc, ↓reduceIte, hcur, htrans]
  exact ⟨_, rfl⟩

/-- Theorem 4.2 (`thm:consistency`, `cross_domain_consistency`, `main.tex:544-558`):
after `syncAll`, every connected domain agrees on the new state `s'`.
Strictly generalizes `main.tex:550-558` by omitting the redundant `source ∈ mdp.domains`
hypothesis, which is already implied by `hsync` (`syncAll_source_mem`). -/
theorem cross_domain_consistency (mdp : MultiDomainPreservation D Id S A)
    {source d : D} {action : A} {aid : Id} {s s' : S} {ds' : D → Id → Option S}
    (hcur : mdp.domainState source aid = some s)
    (htrans : mdp.machine.transition s action = some s')
    (hsync : mdp.syncAll source action aid mdp.domainState = some ds')
    (hconn : d ∈ mdp.connectedDomains mdp.domainState aid) :
    ds' d aid = some s' := by
  classical
  have hsrc : source ∈ mdp.domains := mdp.syncAll_source_mem hsync
  simp only [syncAll, hsrc, ↓reduceIte, hcur, htrans, Option.some.injEq] at hsync
  rw [← hsync]
  simp [hconn]

/-- Theorem 4.3 (`thm:isolation`, `sync_isolation`, `main.tex:560-571`):
synchronization on asset `aid` does not affect any other asset `aid' ≠ aid` on any domain. -/
theorem sync_isolation (mdp : MultiDomainPreservation D Id S A)
    {source d : D} {action : A} {aid aid' : Id} {ds' : D → Id → Option S}
    (hsync : mdp.syncAll source action aid mdp.domainState = some ds')
    (hne : aid' ≠ aid) :
    ds' d aid' = mdp.domainState d aid' := by
  classical
  have hsrc : source ∈ mdp.domains := mdp.syncAll_source_mem hsync
  simp only [syncAll, hsrc, ↓reduceIte] at hsync
  cases hcur : mdp.domainState source aid with
  | none => simp [hcur] at hsync
  | some s =>
    simp only [hcur] at hsync
    cases htr : mdp.machine.transition s action with
    | none => simp [htr] at hsync
    | some s' =>
      simp only [htr, Option.some.injEq] at hsync
      rw [← hsync]
      simp [hne]

/-- `syncAll` preserves cross-domain consistency across all participating domains and all assets. -/
theorem syncAll_preserves_consistency (mdp : MultiDomainPreservation D Id S A)
    {source d₁ d₂ : D} {action : A} {aid aid' : Id}
    {s₁ s₂ : S} {ds' : D → Id → Option S}
    (hsync : mdp.syncAll source action aid mdp.domainState = some ds')
    (hd₁ : d₁ ∈ mdp.domains) (hd₂ : d₂ ∈ mdp.domains)
    (h₁ : ds' d₁ aid' = some s₁) (h₂ : ds' d₂ aid' = some s₂) :
    s₁ = s₂ := by
  classical
  by_cases haid : aid' = aid
  · subst haid
    have hsrc : source ∈ mdp.domains := mdp.syncAll_source_mem hsync
    simp only [syncAll, hsrc, ↓reduceIte] at hsync
    cases hcur : mdp.domainState source aid' with
    | none => simp [hcur] at hsync
    | some s =>
      simp only [hcur] at hsync
      cases htr : mdp.machine.transition s action with
      | none => simp [htr] at hsync
      | some s' =>
        simp only [htr, Option.some.injEq] at hsync
        rw [← hsync] at h₁ h₂
        have hc₁ : d₁ ∈ mdp.connectedDomains mdp.domainState aid' := by
          by_contra hnc
          simp only [hnc, false_and, ↓reduceIte] at h₁
          exact hnc ⟨hd₁, by simp [h₁]⟩
        have hc₂ : d₂ ∈ mdp.connectedDomains mdp.domainState aid' := by
          by_contra hnc
          simp only [hnc, false_and, ↓reduceIte] at h₂
          exact hnc ⟨hd₂, by simp [h₂]⟩
        simp only [hc₁, and_self, ↓reduceIte, Option.some.injEq] at h₁
        simp only [hc₂, and_self, ↓reduceIte, Option.some.injEq] at h₂
        exact h₁.symm.trans h₂
  · rw [mdp.sync_isolation hsync haid] at h₁ h₂
    exact mdp.consistent_init hd₁ hd₂ h₁ h₂

end MultiDomainPreservation

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

private def sampleTransition : Fin 3 → Fin 2 → Option (Fin 3)
  | 0, 0 => some 1
  | 0, 1 => some 2
  | 1, 0 => some 0
  | 1, 1 => some 2
  | 2, _ => none

private def sampleStateMachine : StateMachine (Fin 3) (Fin 2) where
  states := Set.univ
  actions := Set.univ
  transition := sampleTransition
  terminal := {2}
  finite_states := Set.finite_univ
  finite_actions := Set.finite_univ
  terminal_subset := Set.subset_univ _
  terminal_absorbing := by
    intro s a hs _
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    rfl
  transition_closed := fun _ _ _ ↦ Set.mem_univ _
  transition_domain := fun h ↦ absurd (Set.mem_univ _) h

private def swap01 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

private def swappedTransition : Fin 3 → Fin 2 → Option (Fin 3)
  | 0, 0 => some 1
  | 0, 1 => some 2
  | 1, 0 => some 0
  | 1, 1 => some 2
  | 2, _ => none

private def swappedStateMachine : StateMachine (Fin 3) (Fin 2) where
  states := Set.univ
  actions := Set.univ
  transition := swappedTransition
  terminal := {2}
  finite_states := Set.finite_univ
  finite_actions := Set.finite_univ
  terminal_subset := Set.subset_univ _
  terminal_absorbing := by
    intro s a hs _
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    rfl
  transition_closed := fun _ _ _ ↦ Set.mem_univ _
  transition_domain := fun h ↦ absurd (Set.mem_univ _) h

/-- Unconditional non-degenerate witness showing `SymmetricStatePreservation` (and hence
`StateMachine` and `StatePreservation`) is jointly inhabited on nontrivial 3-state, 2-action
machines linked by a non-identity involution `swap01`. -/
theorem symmetricStatePreservation_nonvacuous :
    ∃ ssp : SymmetricStatePreservation (Fin 3) (Fin 2) (Fin 3) (Fin 2),
      ssp.stateMap 0 ≠ 0 ∧
      ssp.source.applyActions 0 [0, 1] = some 2 ∧
      ssp.target.applyActions (ssp.stateMap 0) ([0, 1].map ssp.actionMap) =
        some (ssp.stateMap 2) := by
  let ssp : SymmetricStatePreservation (Fin 3) (Fin 2) (Fin 3) (Fin 2) :=
    { source := sampleStateMachine
      target := swappedStateMachine
      stateMap := swap01
      actionMap := id
      stateMapInv := swap01
      actionMapInv := id
      forward_naturality := by
        intro s a s' _ _ htr
        fin_cases s <;> fin_cases a <;>
          simp only [sampleStateMachine, swappedStateMachine, sampleTransition,
            swappedTransition, swap01, id_eq, Option.some.injEq, reduceCtorEq] at htr ⊢ <;>
          subst htr <;> rfl
      forward_naturality_none := by
        intro s a _ _ htr
        fin_cases s <;> fin_cases a <;>
          simp only [sampleStateMachine, swappedStateMachine, sampleTransition,
            swappedTransition, swap01, id_eq, reduceCtorEq] at htr ⊢
      backward_naturality := by
        intro t b t' _ _ htr
        fin_cases t <;> fin_cases b <;>
          simp only [sampleStateMachine, swappedStateMachine, sampleTransition,
            swappedTransition, swap01, id_eq, Option.some.injEq, reduceCtorEq] at htr ⊢ <;>
          subst htr <;> rfl
      backward_naturality_none := by
        intro t b _ _ htr
        fin_cases t <;> fin_cases b <;>
          simp only [sampleStateMachine, swappedStateMachine, sampleTransition,
            swappedTransition, swap01, id_eq, reduceCtorEq] at htr ⊢
      roundtrip_state_src := by
        intro s _
        fin_cases s <;> rfl
      roundtrip_state_tgt := by
        intro t _
        fin_cases t <;> rfl }
  have happly : ssp.source.applyActions 0 [0, 1] = some 2 := by
    simp [ssp, sampleStateMachine, sampleTransition]
  refine ⟨ssp, by decide, happly, ?_⟩
  have hf :=
    ssp.forward.sequential_preservation (Set.mem_univ 0) (fun _ _ ↦ Set.mem_univ _) happly
  simpa [SymmetricStatePreservation.forward] using hf

/-- Unconditional non-degenerate witness showing `MultiDomainPreservation` is jointly inhabited
on 3 domains and 2 assets, with a nontrivial synchronization updating asset `0` across connected
domains while isolating asset `1`. -/
theorem multiDomainPreservation_nonvacuous :
    ∃ (mdp : MultiDomainPreservation (Fin 3) (Fin 2) (Fin 3) (Fin 2))
      (ds' : Fin 3 → Fin 2 → Option (Fin 3)),
      mdp.syncAll 0 0 0 mdp.domainState = some ds' ∧
      ds' 1 0 = some 1 ∧
      ds' 2 1 = some 0 := by
  let initDs : Fin 3 → Fin 2 → Option (Fin 3) := fun d aid ↦
    if aid = 0 then
      if d = 2 then none else some 0
    else
      if d = 0 then none else some 0
  let mdp : MultiDomainPreservation (Fin 3) (Fin 2) (Fin 3) (Fin 2) :=
    { domains := Set.univ
      machine := sampleStateMachine
      domainState := initDs
      fin_domains := Set.finite_univ
      consistent_init := by
        intro d₁ d₂ aid s₁ s₂ _ _ h₁ h₂
        fin_cases d₁ <;> fin_cases d₂ <;> fin_cases aid <;> simp_all [initDs] }
  have hcur : mdp.domainState 0 0 = some 0 := rfl
  have htr : mdp.machine.transition 0 0 = some 1 := rfl
  obtain ⟨ds', hsync⟩ := mdp.syncAll_eq_some (Set.mem_univ 0) hcur htr
  refine ⟨mdp, ds', hsync, ?_, ?_⟩
  · exact mdp.cross_domain_consistency hcur htr hsync ⟨Set.mem_univ 1, by simp [mdp, initDs]⟩
  · rw [mdp.sync_isolation hsync (by decide : (1 : Fin 2) ≠ 0)]
    rfl

end Papers.arxiv_2604_03844
