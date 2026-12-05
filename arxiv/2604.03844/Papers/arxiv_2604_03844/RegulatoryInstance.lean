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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2604_03844.StatePreservation
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Basic

/-!
# Regulatory State Transition Model and Cross-Domain Synchronization Instance

This module formalizes Sections 2.1, 3, and 4.2 (`Regulatory_Instance.thy`) of Jinwook Kim's paper
*The Cross-Domain State Preservation Functor: A Mechanized Theory of Regulatory State
Synchronization in Isabelle/HOL* (`arXiv:2604.03844`, compiled `main.tex:194-212, 242-398,
574-693`).

## Main definitions

* `Papers.arxiv_2604_03844.RegState`, `Papers.arxiv_2604_03844.RegAction`: the 5 regulatory
  states (`ACTIVE`, `FROZEN`, `SEIZED`, `CONFISCATED`, `RESTRICTED`) and 7 regulatory actions
  (`FREEZE`, `SEIZE`, `CONFISCATE`, `RESTRICT`, `UNFREEZE`, `UNRESTRICT`, `RELEASE`)
  (`main.tex:251-271`).
* `Papers.arxiv_2604_03844.regTransition`: deterministic 5×7 partial transition function
  with 12 valid transitions and 23 invalid (`none`) pairs (`main.tex:273-347`).
* `Papers.arxiv_2604_03844.regStateMachine`: instantiation of `StateMachine` for the regulatory
  domain (`reg_sm`, `main.tex:582-584`).
* `Papers.arxiv_2604_03844.AssetState`, `Papers.arxiv_2604_03844.ChainState`,
  `Papers.arxiv_2604_03844.GlobalState`, `Papers.arxiv_2604_03844.validState`: global
  multi-chain regulatory state and quiescent validity invariant (`main.tex:196-211`).
* `Papers.arxiv_2604_03844.sync`: lock--validate--update--unlock atomic cross-chain
  synchronization protocol (`main.tex:589-609`).

## Main results

* `Papers.arxiv_2604_03844.confiscated_terminal` (Property I1, `main.tex:367-375`),
  `Papers.arxiv_2604_03844.confiscate_universal` (Property I2, `main.tex:377-385`),
  `Papers.arxiv_2604_03844.no_self_loops` (`main.tex:387-395`), and
  `Papers.arxiv_2604_03844.non_terminal_has_action` (`main.tex:397`).
* `Papers.arxiv_2604_03844.regulatory_homomorphism` (`thm:homomorphism`, `main.tex:648-661`):
  successful `sync` updates every connected chain to the same new regulatory state.
* `Papers.arxiv_2604_03844.valid_state_preservation` (`thm:valid-state`, `main.tex:667-680`):
  successful `sync` preserves `validState`.
* `Papers.arxiv_2604_03844.regMultiDomainPreservation` (`reg_multi_domain_instantiation`,
  `main.tex:687-692`): every finite domain set and valid global state instantiates
  `MultiDomainPreservation`.
-/

public section

namespace Papers.arxiv_2604_03844

universe u v w

/-- The five regulatory states a tokenized asset can occupy (`reg_state`, `main.tex:254`). -/
inductive RegState : Type
  /-- Normal trading permitted. -/
  | active
  /-- Temporary trading suspension, reversible. -/
  | frozen
  /-- Court-ordered custody; ownership retained but control lost. -/
  | seized
  /-- Permanent ownership revocation (terminal absorbing state). -/
  | confiscated
  /-- Trading permitted under specific conditions only. -/
  | restricted
  deriving DecidableEq, Repr

/-- Canonical `Fintype` instance for the 5 regulatory states. -/
instance instFintypeRegState : Fintype RegState where
  elems := {.active, .frozen, .seized, .confiscated, .restricted}
  complete s := by cases s <;> simp

/-- The seven regulatory actions triggering state transitions (`reg_action`,
`main.tex:268-269`). -/
inductive RegAction : Type
  /-- Temporarily suspend trading. -/
  | freeze
  /-- Place asset under court-ordered seizure. -/
  | seize
  /-- Permanently revoke ownership (universal from non-terminal states). -/
  | confiscate
  /-- Restrict trading to specific conditions. -/
  | restrict
  /-- Lift a temporary freeze back to `active`. -/
  | unfreeze
  /-- Lift trading restrictions back to `active`. -/
  | unrestrict
  /-- Release a seized asset back to `active`. -/
  | release
  deriving DecidableEq, Repr

/-- Canonical `Fintype` instance for the 7 regulatory actions. -/
instance instFintypeRegAction : Fintype RegAction where
  elems := {.freeze, .seize, .confiscate, .restrict, .unfreeze, .unrestrict, .release}
  complete a := by cases a <;> simp

/-- Deterministic regulatory state transition function (`reg_transition`, Table 1 and Figure 1,
`main.tex:276-347`), defining 12 valid transitions and 23 invalid (`none`) combinations out of 35.
-/
@[expose]
def regTransition : RegState → RegAction → Option RegState
  | .active, .freeze => some .frozen
  | .active, .seize => some .seized
  | .active, .confiscate => some .confiscated
  | .active, .restrict => some .restricted
  | .frozen, .seize => some .seized
  | .frozen, .confiscate => some .confiscated
  | .frozen, .unfreeze => some .active
  | .seized, .confiscate => some .confiscated
  | .seized, .release => some .active
  | .restricted, .freeze => some .frozen
  | .restricted, .confiscate => some .confiscated
  | .restricted, .unrestrict => some .active
  | _, _ => none

/-- Exactly 12 of the 35 `(RegState, RegAction)` pairs are valid transitions (`main.tex:276`). -/
theorem valid_transition_count :
    (Finset.univ.filter fun p : RegState × RegAction ↦ (regTransition p.1 p.2).isSome).card =
      12 := by
  decide

/-- Property I1 (`confiscated_terminal`, `main.tex:367-375`): `confiscated` is terminal, so every
action returns `none`. -/
@[simp]
theorem confiscated_terminal (a : RegAction) : regTransition .confiscated a = none := by
  cases a <;> rfl

/-- Property I2 (`confiscate_universal`, `main.tex:377-385`): `confiscate` transitions every
non-terminal state directly to `confiscated`. -/
theorem confiscate_universal {s : RegState} (hs : s ≠ .confiscated) :
    regTransition s .confiscate = some .confiscated := by
  cases s with
  | confiscated => exact absurd rfl hs
  | active | frozen | seized | restricted => rfl

/-- Property (`no_self_loops`, `main.tex:387-395`): no valid regulatory transition returns to the
same state. -/
theorem no_self_loops {s : RegState} {a : RegAction} (h : regTransition s a = some s) : False := by
  cases s <;> cases a <;> simp [regTransition] at h

/-- Every non-terminal regulatory state admits at least one valid transition
(`non_terminal_has_action`, `main.tex:397`). -/
theorem non_terminal_has_action {s : RegState} (hs : s ≠ .confiscated) :
    ∃ a s', regTransition s a = some s' :=
  ⟨.confiscate, .confiscated, confiscate_universal hs⟩

/-- Design decision (`main.tex:357`): direct `SEIZED → FROZEN` is excluded. -/
theorem seized_freeze_none : regTransition .seized .freeze = none := rfl

/-- Design decision (`main.tex:359`): direct `FROZEN → RESTRICTED` is excluded. -/
theorem frozen_restrict_none : regTransition .frozen .restrict = none := rfl

/-- Complete set of regulatory states (`reg_states`, `main.tex:583`). -/
def regStates : Set RegState := Set.univ

/-- Complete set of regulatory actions (`reg_actions`, `main.tex:583`). -/
def regActions : Set RegAction := Set.univ

/-- Singleton terminal state set `{.confiscated}` (`reg_terminal`, `main.tex:583`). -/
def regTerminal : Set RegState := {.confiscated}

/-- Instantiation of the generic `StateMachine` locale for the regulatory transition model
(`reg_sm`, `main.tex:582-584`). -/
def regStateMachine : StateMachine RegState RegAction where
  states := regStates
  actions := regActions
  transition := regTransition
  terminal := regTerminal
  finite_states := Set.finite_univ
  finite_actions := Set.finite_univ
  terminal_subset := Set.subset_univ _
  terminal_absorbing := by
    intro s a hs _
    simp only [regTerminal, Set.mem_singleton_iff] at hs
    subst hs
    exact confiscated_terminal a
  transition_closed := fun _ _ _ ↦ Set.mem_univ _
  transition_domain := fun h ↦ absurd (Set.mem_univ _) h

/-- The transition function of `regStateMachine` is `regTransition`. -/
@[simp]
theorem regStateMachine_transition (s : RegState) (a : RegAction) :
    regStateMachine.transition s a = regTransition s a := by
  rfl

/-- Every regulatory state belongs to `regStateMachine.states`. -/
@[simp]
theorem mem_regStateMachine_states (s : RegState) : s ∈ regStateMachine.states := by
  trivial

/-- Every regulatory action belongs to `regStateMachine.actions`. -/
@[simp]
theorem mem_regStateMachine_actions (a : RegAction) : a ∈ regStateMachine.actions := by
  trivial

/-- Membership characterization for `regStateMachine.terminal`. -/
@[simp]
theorem mem_regStateMachine_terminal_iff (s : RegState) :
    s ∈ regStateMachine.terminal ↔ s = .confiscated := by
  rfl

/-- Two-step indirect path `SEIZED → ACTIVE → FROZEN` (`main.tex:357`). -/
theorem seized_to_frozen_via_release :
    regStateMachine.applyActions .seized [.release, .freeze] = some .frozen := by
  simp [regTransition]

/-- Two-step indirect path `FROZEN → ACTIVE → RESTRICTED` (`main.tex:359`). -/
theorem frozen_to_restricted_via_unfreeze :
    regStateMachine.applyActions .frozen [.unfreeze, .restrict] = some .restricted := by
  simp [regTransition]

/-- Per-chain asset record containing asset identifier, regulatory state, owner, and lock status
(`asset_state`, `main.tex:202`). -/
@[ext]
structure AssetState (AssetId : Type v) (Owner : Type w) where
  /-- Identifier of the asset. -/
  assetId : AssetId
  /-- Current regulatory state on this chain. -/
  regState : RegState
  /-- Owner identifier. -/
  owner : Owner
  /-- Local lock status flag recorded on the asset. -/
  locked : Bool

/-- Per-chain state mapping each asset identifier to an optional `AssetState`
(`chain_state`, `main.tex:202`). -/
abbrev ChainState (AssetId : Type v) (Owner : Type w) : Type (max v w) :=
  AssetId → Option (AssetState AssetId Owner)

/-- Global multi-chain state recording per-chain asset states and global per-asset locks
(`global_state`, `main.tex:197-200`). -/
@[ext]
structure GlobalState (ChainId : Type u) (AssetId : Type v) (Owner : Type w) where
  /-- Mapping from each chain identifier to its local `ChainState` (`gs_chains`). -/
  chains : ChainId → ChainState AssetId Owner
  /-- Global per-asset lock status (`gs_locks`). -/
  locks : AssetId → Bool

section GlobalStateOps

variable {C : Type u} {A : Type v} {O : Type w}

/-- Predicate asserting that asset `aid` exists on chain `c` (`asset_exists`, `main.tex:655`). -/
def assetExists (gs : GlobalState C A O) (c : C) (aid : A) : Prop :=
  (gs.chains c aid).isSome = true

/-- Reads the regulatory state of asset `aid` on chain `c`, returning `none` if absent
(`get_reg_state`, `main.tex:594`). -/
def getRegState (gs : GlobalState C A O) (c : C) (aid : A) : Option RegState :=
  (gs.chains c aid).map AssetState.regState

/-- Predicate asserting that the global lock on asset `aid` is currently held
(`is_locked`, `main.tex:1004`). -/
def isLocked (gs : GlobalState C A O) (aid : A) : Prop :=
  gs.locks aid = true

/-- Cross-chain consistency predicate: all chains holding asset `aid` agree on its regulatory state
(`consistent_state`, `main.tex:208, 211`). -/
def consistentState (gs : GlobalState C A O) : Prop :=
  ∀ c₁ c₂ aid s₁ s₂,
    getRegState gs c₁ aid = some s₁ → getRegState gs c₂ aid = some s₂ → s₁ = s₂

/-- Quiescent lock invariant: no asset is locked in quiescent states
(`no_locked_without_reason`, `main.tex:208, 211`). -/
def noLockedWithoutReason (gs : GlobalState C A O) : Prop :=
  ∀ aid, ¬ isLocked gs aid

/-- Global validity invariant (`valid_state`, `main.tex:207-209`). -/
def validState (gs : GlobalState C A O) : Prop :=
  consistentState gs ∧ noLockedWithoutReason gs

/-- Set of chains on which asset `aid` exists (`connected_chains`, `main.tex:603, 659`). -/
def connectedChains (gs : GlobalState C A O) (aid : A) : Set C :=
  {c | assetExists gs c aid}

/-- Reading `some s` from `getRegState` implies `assetExists`. -/
theorem assetExists_of_getRegState_eq_some {gs : GlobalState C A O} {c : C} {aid : A}
    {s : RegState} (h : getRegState gs c aid = some s) :
    assetExists gs c aid := by
  simp only [getRegState, Option.map_eq_some_iff] at h
  rcases h with ⟨st, hst, _⟩
  simp [assetExists, hst]

/-- A valid quiescent state holds no lock on any asset. -/
theorem not_isLocked_of_validState {gs : GlobalState C A O} (hvalid : validState gs) (aid : A) :
    ¬ isLocked gs aid :=
  hvalid.2 aid

/-- Membership in `connectedChains gs aid` is equivalent to `assetExists gs c aid`. -/
theorem mem_connectedChains_iff {gs : GlobalState C A O} {c : C} {aid : A} :
    c ∈ connectedChains gs aid ↔ assetExists gs c aid := Iff.rfl

/-- Characterization of `getRegState` in terms of `gs.chains`. -/
theorem getRegState_eq_map (gs : GlobalState C A O) (c : C) (aid : A) :
    getRegState gs c aid = (gs.chains c aid).map AssetState.regState := by
  rfl

/-- Characterization of `isLocked` in terms of `gs.locks`. -/
theorem isLocked_iff (gs : GlobalState C A O) (aid : A) :
    isLocked gs aid ↔ gs.locks aid = true := by
  rfl

/-- Characterization of `validState` as cross-chain consistency and no quiescent locks. -/
theorem validState_iff (gs : GlobalState C A O) :
    validState gs ↔ consistentState gs ∧ noLockedWithoutReason gs := by
  rfl

/-- Characterization of `consistentState`. -/
theorem consistentState_iff (gs : GlobalState C A O) :
    consistentState gs ↔
      ∀ c₁ c₂ aid s₁ s₂,
        getRegState gs c₁ aid = some s₁ →
        getRegState gs c₂ aid = some s₂ →
        s₁ = s₂ := by
  rfl

/-- Characterization of `noLockedWithoutReason`. -/
theorem noLockedWithoutReason_iff (gs : GlobalState C A O) :
    noLockedWithoutReason gs ↔ ∀ aid, ¬ isLocked gs aid := by
  rfl

/-- Atomic lock acquisition on asset `aid` (`acquire_lock`, `main.tex:600`): fails (`none`) if
already locked, otherwise sets `locks aid := true` without modifying `chains`. -/
noncomputable def acquireLock (gs : GlobalState C A O) (aid : A) : Option (GlobalState C A O) :=
  if gs.locks aid then none
  else
    some { gs with
      locks := fun a ↦ @ite _ (a = aid) (Classical.propDecidable _) true (gs.locks a) }

/-- Atomic lock release on asset `aid` (`release_lock`, `main.tex:607`): clears `locks aid := false`
without modifying `chains`. -/
noncomputable def releaseLock (gs : GlobalState C A O) (aid : A) : GlobalState C A O :=
  { gs with
    locks := fun a ↦ @ite _ (a = aid) (Classical.propDecidable _) false (gs.locks a) }

/-- Updates the regulatory state of asset `aid` to `newSt` on every chain in `targets`, leaving all
other chains, assets, and locks unchanged (`update_all_chains`, `main.tex:605`). -/
noncomputable def updateAllChains (gs : GlobalState C A O) (aid : A) (newSt : RegState)
    (targets : Set C) : GlobalState C A O :=
  { gs with
    chains := fun c a ↦
      @ite _ (c ∈ targets ∧ a = aid) (Classical.propDecidable _)
        ((gs.chains c a).map fun st ↦ { st with regState := newSt })
        (gs.chains c a) }

/-- Atomic cross-chain synchronization protocol (`sync`, `main.tex:589-609`, Figure 3):
(1) read source state, (2) validate transition, (3) acquire lock, (4) update all connected chains,
and (5) release lock. -/
noncomputable def sync (source : C) (action : RegAction) (aid : A)
    (gs : GlobalState C A O) : Option (GlobalState C A O) :=
  match getRegState gs source aid with
  | none => none
  | some currentSt =>
    match regTransition currentSt action with
    | none => none
    | some newSt =>
      match acquireLock gs aid with
      | none => none
      | some gsLocked =>
        let targets := connectedChains gs aid
        let gsUpdated := updateAllChains gsLocked aid newSt targets
        some (releaseLock gsUpdated aid)

/-- `lock_acquire_success` (`main.tex:1011`): if asset `aid` is not locked, `acquireLock` succeeds,
preserving `chains`, acquiring the lock on `aid`, and leaving other locks unchanged. -/
theorem lock_acquire_success {gs : GlobalState C A O} {aid : A}
    (hnotLocked : ¬ isLocked gs aid) :
    ∃ gsLocked, acquireLock gs aid = some gsLocked ∧
      gsLocked.chains = gs.chains ∧
      isLocked gsLocked aid ∧
      ∀ a, a ≠ aid → gsLocked.locks a = gs.locks a := by
  classical
  have hf : gs.locks aid = false := by
    cases h : gs.locks aid
    · rfl
    · exact absurd h hnotLocked
  refine ⟨{ gs with
      locks := fun a ↦ @ite _ (a = aid) (Classical.propDecidable _) true (gs.locks a) },
    ?_, rfl, ?_, ?_⟩
  · simp [acquireLock, hf]
  · simp [isLocked]
  · intro a hne
    simp [hne]

/-- Step (1) of `main.tex:663`: `acquireLock` does not modify `chains`. -/
theorem acquireLock_chains {gs gsLocked : GlobalState C A O} {aid : A}
    (h : acquireLock gs aid = some gsLocked) :
    gsLocked.chains = gs.chains := by
  simp only [acquireLock] at h
  cases hlock : gs.locks aid with
  | true => simp [hlock] at h
  | false =>
    simp only [hlock, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [← h]

/-- `acquireLock` leaves locks on all other assets unchanged. -/
theorem acquireLock_locks_of_ne {gs gsLocked : GlobalState C A O} {aid a : A}
    (h : acquireLock gs aid = some gsLocked) (hne : a ≠ aid) :
    gsLocked.locks a = gs.locks a := by
  classical
  simp only [acquireLock] at h
  cases hlock : gs.locks aid with
  | true => simp [hlock] at h
  | false =>
    simp only [hlock, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
    simp [hne]

/-- Step (4) of `main.tex:663`: `releaseLock` does not modify `chains`. -/
theorem releaseLock_chains (gs : GlobalState C A O) (aid : A) :
    (releaseLock gs aid).chains = gs.chains := by
  rfl

/-- `releaseLock` releases the lock on `aid`. -/
theorem releaseLock_not_isLocked (gs : GlobalState C A O) (aid : A) :
    ¬ isLocked (releaseLock gs aid) aid := by
  classical
  simp [releaseLock, isLocked]

/-- `releaseLock` leaves locks on all other assets unchanged. -/
theorem releaseLock_locks_of_ne (gs : GlobalState C A O) {aid a : A} (hne : a ≠ aid) :
    (releaseLock gs aid).locks a = gs.locks a := by
  classical
  simp [releaseLock, hne]

/-- `updateAllChains` does not modify `locks`. -/
theorem updateAllChains_locks (gs : GlobalState C A O) (aid : A) (newSt : RegState)
    (targets : Set C) :
    (updateAllChains gs aid newSt targets).locks = gs.locks := by
  rfl

/-- Step (3) of `main.tex:663`: `updateAllChains` sets the regulatory state of `aid` to `newSt`
on every chain `c ∈ targets` where `aid` exists. -/
theorem updateAllChains_getRegState_mem (gs : GlobalState C A O) {c : C} {aid : A}
    {newSt : RegState} {targets : Set C}
    (htarget : c ∈ targets) (hexists : assetExists gs c aid) :
    getRegState (updateAllChains gs aid newSt targets) c aid = some newSt := by
  classical
  simp only [assetExists, Option.isSome_iff_exists] at hexists
  rcases hexists with ⟨st, hst⟩
  simp [getRegState, updateAllChains, htarget, hst]

/-- `updateAllChains` preserves the regulatory state of `aid` on chains outside `targets`. -/
theorem updateAllChains_getRegState_not_mem (gs : GlobalState C A O) {c : C} {aid : A}
    {newSt : RegState} {targets : Set C} (hnot : c ∉ targets) :
    getRegState (updateAllChains gs aid newSt targets) c aid = getRegState gs c aid := by
  classical
  simp [getRegState, updateAllChains, hnot]

/-- `updateAllChains` leaves all other assets `aid' ≠ aid` unchanged on every chain. -/
theorem updateAllChains_getRegState_of_ne (gs : GlobalState C A O) (c : C) {aid aid' : A}
    (newSt : RegState) (targets : Set C) (hne : aid' ≠ aid) :
    getRegState (updateAllChains gs aid newSt targets) c aid' = getRegState gs c aid' := by
  classical
  simp [getRegState, updateAllChains, hne]

/-- If asset `aid` is already locked, `sync` fails and returns `none` (Figure 3, `main.tex:638`).
-/
theorem sync_eq_none_of_isLocked {gs : GlobalState C A O} {source : C} {action : RegAction}
    {aid : A} (hlocked : isLocked gs aid) :
    sync source action aid gs = none := by
  cases hcur : getRegState gs source aid with
  | none => simp [sync, hcur]
  | some s =>
    cases htr : regTransition s action with
    | none => simp [sync, hcur, htr]
    | some s' =>
      have hlock : gs.locks aid = true := hlocked
      simp [sync, hcur, htr, acquireLock, hlock]

/-- Semantic unfolding equation for `sync` when source state, transition, and lock acquisition
all succeed (`main.tex:589-609`). -/
theorem sync_eq_some_of_acquireLock
    {gs gsLocked : GlobalState C A O} {source : C} {action : RegAction}
    {aid : A} {s s' : RegState}
    (hcur : getRegState gs source aid = some s)
    (htrans : regTransition s action = some s')
    (hacq : acquireLock gs aid = some gsLocked) :
    sync source action aid gs =
      some (releaseLock (updateAllChains gsLocked aid s' (connectedChains gs aid)) aid) := by
  simp [sync, hcur, htrans, hacq]

/-- Theorem 4.4 (`thm:homomorphism`, `regulatory_homomorphism`, `main.tex:648-661`):
if `sync` succeeds on a valid transition `s → s'`, every chain connected to `aid` agrees on `s'`.
Strictly generalizes `main.tex:653-661` by omitting the redundant hypotheses `validState gs` and
`assetExists gs source aid` (implied by `hcur`). -/
theorem regulatory_homomorphism
    {gs gs' : GlobalState C A O} {source c : C} {action : RegAction}
    {aid : A} {s s' : RegState}
    (hcur : getRegState gs source aid = some s)
    (htrans : regTransition s action = some s')
    (hsync : sync source action aid gs = some gs')
    (hconn : c ∈ connectedChains gs aid) :
    getRegState gs' c aid = some s' := by
  simp only [sync, hcur, htrans] at hsync
  cases hacq : acquireLock gs aid with
  | none => simp [hacq] at hsync
  | some gsLocked =>
    simp only [hacq, Option.some.injEq] at hsync
    have hchains : gsLocked.chains = gs.chains := acquireLock_chains hacq
    have hexists : assetExists gsLocked c aid := by
      have hc : assetExists gs c aid := mem_connectedChains_iff.mp hconn
      simpa [assetExists, hchains] using hc
    have hupd :
        getRegState (updateAllChains gsLocked aid s' (connectedChains gs aid)) c aid = some s' :=
      updateAllChains_getRegState_mem gsLocked hconn hexists
    rw [← hsync]
    simpa [getRegState, releaseLock_chains] using hupd

/-- Per-asset isolation for `sync`: synchronizing `aid` leaves every other asset `aid' ≠ aid`
unchanged on every chain. -/
theorem sync_isolation_reg
    {gs gs' : GlobalState C A O} {source c : C} {action : RegAction} {aid aid' : A}
    (hsync : sync source action aid gs = some gs') (hne : aid' ≠ aid) :
    getRegState gs' c aid' = getRegState gs c aid' := by
  simp only [sync] at hsync
  cases hcur : getRegState gs source aid with
  | none => simp [hcur] at hsync
  | some s =>
    simp only [hcur] at hsync
    cases htr : regTransition s action with
    | none => simp [htr] at hsync
    | some s' =>
      simp only [htr] at hsync
      cases hacq : acquireLock gs aid with
      | none => simp [hacq] at hsync
      | some gsLocked =>
        simp only [hacq, Option.some.injEq] at hsync
        have hchains : gsLocked.chains = gs.chains := acquireLock_chains hacq
        rw [← hsync]
        have hrel :
            getRegState (releaseLock (updateAllChains gsLocked aid s' (connectedChains gs aid))
              aid) c aid' =
              getRegState (updateAllChains gsLocked aid s' (connectedChains gs aid)) c aid' := by
          simp [getRegState, releaseLock_chains]
        rw [hrel, updateAllChains_getRegState_of_ne gsLocked c s' (connectedChains gs aid) hne]
        simp [getRegState, hchains]

/-- Theorem 4.5 (`thm:valid-state`, `valid_state_preservation`, `main.tex:667-680`):
the `sync` operation preserves the `validState` inductive invariant.
Strictly generalizes `main.tex:672-680` by omitting the hypotheses `assetExists gs source aid`,
`getRegState gs source aid = some s`, `regTransition s action = some s'` (all implied by `hsync`),
and `finite (connectedChains gs aid)` (unneeded under pointwise update). -/
theorem valid_state_preservation
    {gs gs' : GlobalState C A O} {source : C} {action : RegAction} {aid : A}
    (hvalid : validState gs)
    (hsync : sync source action aid gs = some gs') :
    validState gs' := by
  have hsyncOrig := hsync
  simp only [sync] at hsync
  cases hcur : getRegState gs source aid with
  | none => simp [hcur] at hsync
  | some s =>
    simp only [hcur] at hsync
    cases htr : regTransition s action with
    | none => simp [htr] at hsync
    | some s' =>
      simp only [htr] at hsync
      cases hacq : acquireLock gs aid with
      | none => simp [hacq] at hsync
      | some gsLocked =>
        simp only [hacq, Option.some.injEq] at hsync
        have hchains : gsLocked.chains = gs.chains := acquireLock_chains hacq
        constructor
        · -- Step 1: `consistentState gs'`
          intro c₁ c₂ aid' s₁ s₂ h₁ h₂
          by_cases haid : aid' = aid
          · subst haid
            have hconn₁ : c₁ ∈ connectedChains gs aid' := by
              by_contra hnc
              rw [← hsync] at h₁
              have hrel :
                  getRegState (releaseLock
                    (updateAllChains gsLocked aid' s' (connectedChains gs aid')) aid') c₁ aid' =
                    getRegState (updateAllChains gsLocked aid' s' (connectedChains gs aid'))
                      c₁ aid' := by
                simp [getRegState, releaseLock_chains]
              rw [hrel, updateAllChains_getRegState_not_mem gsLocked hnc] at h₁
              simp only [getRegState, hchains] at h₁
              exact hnc (assetExists_of_getRegState_eq_some h₁)
            have hconn₂ : c₂ ∈ connectedChains gs aid' := by
              by_contra hnc
              rw [← hsync] at h₂
              have hrel :
                  getRegState (releaseLock
                    (updateAllChains gsLocked aid' s' (connectedChains gs aid')) aid') c₂ aid' =
                    getRegState (updateAllChains gsLocked aid' s' (connectedChains gs aid'))
                      c₂ aid' := by
                simp [getRegState, releaseLock_chains]
              rw [hrel, updateAllChains_getRegState_not_mem gsLocked hnc] at h₂
              simp only [getRegState, hchains] at h₂
              exact hnc (assetExists_of_getRegState_eq_some h₂)
            have hr₁ := regulatory_homomorphism hcur htr hsyncOrig hconn₁
            have hr₂ := regulatory_homomorphism hcur htr hsyncOrig hconn₂
            exact Option.some.inj (h₁.symm.trans hr₁) |>.trans
              (Option.some.inj (hr₂.symm.trans h₂))
          · rw [sync_isolation_reg hsyncOrig haid] at h₁ h₂
            exact hvalid.1 c₁ c₂ aid' s₁ s₂ h₁ h₂
        · -- Step 2: `noLockedWithoutReason gs'`
          intro a
          by_cases ha : a = aid
          · subst ha
            rw [← hsync]
            exact releaseLock_not_isLocked _ a
          · rw [← hsync]
            intro hlocked
            simp only [isLocked, releaseLock_locks_of_ne _ ha, updateAllChains_locks,
              acquireLock_locks_of_ne hacq ha] at hlocked
            exact hvalid.2 a hlocked

/-- Domain-state projection of a `GlobalState` (`reg_domain_state`, `main.tex:691`). -/
def regDomainState (gs : GlobalState C A O) (c : C) (aid : A) : Option RegState :=
  getRegState gs c aid

/-- Multi-domain locale instantiation (`reg_multi_domain_instantiation`, `main.tex:687-692`):
for any finite set of domains `doms` and any valid global state `gs`, the regulatory model
instantiates `MultiDomainPreservation`. -/
def regMultiDomainPreservation (doms : Set C) (hfin : doms.Finite)
    (gs : GlobalState C A O) (hvalid : validState gs) :
    MultiDomainPreservation C A RegState RegAction where
  domains := doms
  machine := regStateMachine
  domainState := regDomainState gs
  fin_domains := hfin
  consistent_init := fun _ _ h₁ h₂ ↦ hvalid.1 _ _ _ _ _ h₁ h₂

/-- The participating domain set of `regMultiDomainPreservation` is `doms`. -/
@[simp]
theorem regMultiDomainPreservation_domains (doms : Set C) (hfin : doms.Finite)
    (gs : GlobalState C A O) (hvalid : validState gs) :
    (regMultiDomainPreservation doms hfin gs hvalid).domains = doms := by
  rfl

/-- The underlying state machine of `regMultiDomainPreservation` is `regStateMachine`. -/
@[simp]
theorem regMultiDomainPreservation_machine (doms : Set C) (hfin : doms.Finite)
    (gs : GlobalState C A O) (hvalid : validState gs) :
    (regMultiDomainPreservation doms hfin gs hvalid).machine = regStateMachine := by
  rfl

/-- The domain state of `regMultiDomainPreservation` reads `getRegState gs`. -/
@[simp]
theorem regMultiDomainPreservation_domainState (doms : Set C) (hfin : doms.Finite)
    (gs : GlobalState C A O) (hvalid : validState gs) (c : C) (aid : A) :
    (regMultiDomainPreservation doms hfin gs hvalid).domainState c aid =
      getRegState gs c aid := by
  rfl

end GlobalStateOps

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness on 3 chains (`Fin 3`) and 2 assets (`Fin 2`) demonstrating
that `validState`, `regulatory_homomorphism`, `sync_isolation_reg`, and `valid_state_preservation`
are jointly inhabited and nontrivial: freezing asset `0` on chain `0` updates both connected chains
`0` and `1` to `frozen`, leaves asset `1` in `restricted` on chains `1` and `2`, and preserves
`validState`. -/
theorem regulatory_sync_nonvacuous :
    ∃ (gs gs' : GlobalState (Fin 3) (Fin 2) ℕ),
      validState gs ∧
      sync 0 .freeze 0 gs = some gs' ∧
      getRegState gs' 1 0 = some .frozen ∧
      getRegState gs' 2 1 = some .restricted ∧
      validState gs' := by
  let a0 : AssetState (Fin 2) ℕ := ⟨0, .active, 100, false⟩
  let a1 : AssetState (Fin 2) ℕ := ⟨1, .restricted, 200, false⟩
  let gs : GlobalState (Fin 3) (Fin 2) ℕ :=
    { chains := fun c aid ↦
        if aid = 0 then
          if c = 2 then none else some a0
        else
          if c = 0 then none else some a1
      locks := fun _ ↦ false }
  have hvalid : validState gs := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ aid s₁ s₂ h₁ h₂
      by_cases haid : aid = 0
      · subst haid
        have hs₁ : s₁ = .active := by
          by_cases hc : c₁ = 2 <;> simp [gs, getRegState, a0, hc] at h₁
          exact h₁.symm
        have hs₂ : s₂ = .active := by
          by_cases hc : c₂ = 2 <;> simp [gs, getRegState, a0, hc] at h₂
          exact h₂.symm
        exact hs₁.trans hs₂.symm
      · have hs₁ : s₁ = .restricted := by
          by_cases hc : c₁ = 0 <;> simp [gs, getRegState, a1, haid, hc] at h₁
          exact h₁.symm
        have hs₂ : s₂ = .restricted := by
          by_cases hc : c₂ = 0 <;> simp [gs, getRegState, a1, haid, hc] at h₂
          exact h₂.symm
        exact hs₁.trans hs₂.symm
    · intro aid hlock
      simp [isLocked, gs] at hlock
  have hcur : getRegState gs 0 0 = some .active := by
    simp [gs, getRegState, a0]
  have htr : regTransition .active .freeze = some .frozen := rfl
  obtain ⟨gsLocked, hacq, _, _, _⟩ := lock_acquire_success (not_isLocked_of_validState hvalid 0)
  let gs' := releaseLock (updateAllChains gsLocked 0 .frozen (connectedChains gs 0)) 0
  have hsync : sync 0 .freeze 0 gs = some gs' := by
    simp [sync, hcur, htr, hacq, gs']
  have hconn₁ : (1 : Fin 3) ∈ connectedChains gs 0 := by
    simp [connectedChains, assetExists, gs, a0]
  have hhom := regulatory_homomorphism hcur htr hsync hconn₁
  have hiso : getRegState gs' 2 1 = some .restricted := by
    rw [sync_isolation_reg hsync (by decide : (1 : Fin 2) ≠ 0)]
    simp [gs, getRegState, a1]
  exact ⟨gs, gs', hvalid, hsync, hhom, hiso, valid_state_preservation hvalid hsync⟩

end Papers.arxiv_2604_03844
