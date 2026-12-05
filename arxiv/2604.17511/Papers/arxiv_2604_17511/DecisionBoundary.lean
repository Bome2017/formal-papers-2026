module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fernandez, "Atomic Decision
   Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility in
   Autonomous Systems", arXiv:2604.17511, https://arxiv.org/abs/2604.17511, DOI:
   https://doi.org/10.5281/zenodo.19670649. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17511.SystemModel
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# The Decision Boundary Model (`arXiv:2604.17511`, §3)

This module formalizes the Decision Boundary Model of Section 3 of `arXiv:2604.17511`:
escalation-extended states (`def:escstate`), the atomic boundary function and atomic decision
boundary LTS (`def:atomic`, `def:esctrans`), split evaluation systems (`def:split`, `asm:env`),
and the supervisor resolution function (`def:resolve`).

## Main definitions

- `EscalationState`: extended state space `Ŝ = S × P_fin(S × A)` (`def:escstate`).
- `atomicBoundary`: single-step boundary function `F : Ŝ × A → D × Ŝ` (`def:atomic`,
  `def:esctrans`).
- `AtomicLabel`, `AtomicSystem`, `canonicalAtomicSystem`: structural specification and canonical
  construction of an atomic decision boundary LTS (`def:atomic`).
- `SplitLabel`, `SplitSystem`, `CanonicalSplitState`, `canonicalSplitSystem`: structural
  specification and canonical construction of a split evaluation LTS satisfying Assumption 2.6
  (`def:split`, `asm:env`).
- `ResolutionDisposition`, `ResolutionConsistent`, `resolve`: binary supervisor resolution
  dispositions and partial resolution function (`def:resolve`).

## Main results

- `AtomicSystem.preservesAdmissibility_of_consistent`: every atomic decision boundary system with
  a consistent decision function preserves admissibility across all execution traces.
- `SplitSystem.env_interleave_mTr`: arbitrary finite sequences of environment transitions can
  interleave between decision and execution in any split evaluation system (`def:split`(2)).
- `canonicalSplitSystem_preservesAdmissibility_of_sequential`: in a sequential environment with
  no environment transitions, the canonical split system preserves admissibility (`rem:scope`).
- `resolve_allow_of_mem`, `resolve_refuse_of_mem`, `resolve_eq_none_of_not_mem`: exact equations
  and domain characterization of `resolve` (`def:resolve`).
-/

public section

namespace Papers.arxiv_2604_17511

universe u v w u'

/-! ### Escalation-Extended State Space (`def:escstate`) -/

/-- The escalation-extended state space `Ŝ = S × Req`, where `Req = P_fin(S × A)` is the set of
finite sets of pending `(originating state, action)` requests (`def:escstate`). -/
@[ext]
structure EscalationState (S : Type u) (A : Type v) : Type (max u v) where
  /-- The current underlying system state `s ∈ S`. -/
  state : S
  /-- The set of pending `(originating state, action)` requests `P ⊆ S × A`. -/
  pending : Set (S × A)
  /-- Finiteness of the pending request set `P`. -/
  pending_finite : pending.Finite

namespace EscalationState

variable {S : Type u} {A : Type v}

/-- Construct an escalation state with underlying state `s` and empty pending request set. -/
def empty (s : S) : EscalationState S A where
  state := s
  pending := ∅
  pending_finite := Set.finite_empty

/-- Update only the underlying state component to `s'`, preserving `pending`. -/
def withState (sHat : EscalationState S A) (s' : S) : EscalationState S A where
  state := s'
  pending := sHat.pending
  pending_finite := sHat.pending_finite

/-- Insert a pending request `req = (s, a)` into `pending`, leaving `state` unchanged
(`def:esctrans`). -/
def addPending (sHat : EscalationState S A) (req : S × A) : EscalationState S A where
  state := sHat.state
  pending := insert req sHat.pending
  pending_finite := sHat.pending_finite.insert req

/-- Remove a resolved pending request `req` from `pending` and update the underlying state to `s'`
(`def:resolve`). -/
def removePendingWithState (sHat : EscalationState S A) (s' : S) (req : S × A) :
    EscalationState S A where
  state := s'
  pending := sHat.pending \ {req}
  pending_finite := sHat.pending_finite.sdiff

@[simp]
theorem state_empty (s : S) : (empty (A := A) s).state = s := by rfl

@[simp]
theorem pending_empty (s : S) : (empty (A := A) s).pending = ∅ := by rfl

@[simp]
theorem state_withState (sHat : EscalationState S A) (s' : S) :
    (sHat.withState s').state = s' := by rfl

@[simp]
theorem pending_withState (sHat : EscalationState S A) (s' : S) :
    (sHat.withState s').pending = sHat.pending := by rfl

@[simp]
theorem state_addPending (sHat : EscalationState S A) (req : S × A) :
    (sHat.addPending req).state = sHat.state := by rfl

@[simp]
theorem pending_addPending (sHat : EscalationState S A) (req : S × A) :
    (sHat.addPending req).pending = insert req sHat.pending := by rfl

@[simp]
theorem state_removePendingWithState (sHat : EscalationState S A) (s' : S) (req : S × A) :
    (sHat.removePendingWithState s' req).state = s' := by rfl

@[simp]
theorem pending_removePendingWithState (sHat : EscalationState S A) (s' : S) (req : S × A) :
    (sHat.removePendingWithState s' req).pending = sHat.pending \ {req} := by rfl

end EscalationState

/-! ### Atomic Decision Boundary (`def:atomic`, `def:esctrans`, `rem:fvscomp`) -/

/-- Pointwise pair `(D, T)` on `S × A`, demonstrating that the bare function signature
`S × A → D × S` is available to any system (`rem:fvscomp`). -/
def pointwiseDecisionTransition {S : Type u} {A : Type v}
    (D : S → A → Disposition) (T : S → A → S) (s : S) (a : A) : Disposition × S :=
  (D s a, T s a)

/-- The atomic decision boundary function `F : Ŝ × A → D × Ŝ` jointly determining the disposition
`d = D(s, a)` and post-transition escalation state `ŝ'` (`def:atomic`, `def:esctrans`). -/
def atomicBoundary {S : Type u} {A : Type v}
    (D : S → A → Disposition) (T : S → A → S)
    (sHat : EscalationState S A) (a : A) : Disposition × EscalationState S A :=
  match D sHat.state a with
  | .allow => (.allow, sHat.withState (T sHat.state a))
  | .refuse => (.refuse, sHat)
  | .escalate => (.escalate, sHat.addPending (sHat.state, a))

/-- Equation `(eq:atomic-decision)`: the first projection of `atomicBoundary` is `D(s, a)`. -/
@[simp]
theorem atomicBoundary_fst {S : Type u} {A : Type v}
    (D : S → A → Disposition) (T : S → A → S)
    (sHat : EscalationState S A) (a : A) :
    (atomicBoundary D T sHat a).1 = D sHat.state a := by
  unfold atomicBoundary
  cases D sHat.state a <;> rfl

/-- Equation `(eq:atomic-transition)`: when `D(s, a) = Allow`, `atomicBoundary` transitions to
`(T(s, a), P)`. -/
theorem atomicBoundary_of_allow {S : Type u} {A : Type v}
    {D : S → A → Disposition} {T : S → A → S} {sHat : EscalationState S A} {a : A}
    (h : D sHat.state a = .allow) :
    atomicBoundary D T sHat a = (.allow, sHat.withState (T sHat.state a)) := by
  unfold atomicBoundary
  rw [h]

/-- Equation `(eq:atomic-refuse)`: when `D(s, a) = Refuse`, `atomicBoundary` leaves `(s, P)`
unchanged. -/
theorem atomicBoundary_of_refuse {S : Type u} {A : Type v}
    {D : S → A → Disposition} {T : S → A → S} {sHat : EscalationState S A} {a : A}
    (h : D sHat.state a = .refuse) :
    atomicBoundary D T sHat a = (.refuse, sHat) := by
  unfold atomicBoundary
  rw [h]

/-- Equation `(eq:atomic-escalate)` / Definition 3.9 (`def:esctrans`): when `D(s, a) = Escalate`,
`atomicBoundary` records `(s, a)` in `pending` and leaves the underlying state `s` unchanged. -/
theorem atomicBoundary_of_escalate {S : Type u} {A : Type v}
    {D : S → A → Disposition} {T : S → A → S} {sHat : EscalationState S A} {a : A}
    (h : D sHat.state a = .escalate) :
    atomicBoundary D T sHat a = (.escalate, sHat.addPending (sHat.state, a)) := by
  unfold atomicBoundary
  rw [h]

/-- Transition labels of an atomic decision boundary LTS: either a single indivisible agent step
`(a, d)` recording both the agent action and its atomically determined disposition, or an
environment action `e` (`def:atomic`). -/
inductive AtomicLabel (A : Type u) (E : Type v) : Type (max u v) where
  /-- Single indivisible agent transition for action `a` with disposition `d`. -/
  | agent (a : A) (d : Disposition)
  /-- Environment transition `e ∈ A_env`. -/
  | env (e : E)
  deriving DecidableEq, Repr

/-- An atomic decision boundary system over state space `S`, agent actions `A`, environment
transitions `envLTS`, decision function `D`, and transition function `T` (`def:atomic`).
Any concrete LTS on state space `Q` realizing the single-step indivisibility axiom is an instance.
-/
structure AtomicSystem {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S) (Q : Type u') where
  /-- The underlying labeled transition system. -/
  lts : Cslib.LTS Q (AtomicLabel A E)
  /-- Projection from concrete states `Q` to the escalation-extended state space `Ŝ`. -/
  toEscState : Q → EscalationState S A
  /-- Every atomic agent transition matches `atomicBoundary` in a single indivisible step. -/
  agent_tr_sound : ∀ q a d q',
    lts.Tr q (.agent a d) q' → (d, toEscState q') = atomicBoundary D T (toEscState q) a
  /-- Every state can execute the single atomic boundary step for any agent action `a`. -/
  agent_tr_exists : ∀ q a, ∃ q', lts.Tr q (.agent a (D (toEscState q).state a)) q'
  /-- Environment transitions follow `envLTS` on the `S`-component and preserve `pending`. -/
  env_tr_sound : ∀ q e q',
    lts.Tr q (.env e) q' →
      envLTS.Tr (toEscState q).state e (toEscState q').state ∧
      (toEscState q').pending = (toEscState q).pending
  /-- Uncontrollability: any enabled environment step on `S` is enabled on `Q`. -/
  env_tr_exists : ∀ q e s',
    envLTS.Tr (toEscState q).state e s' →
      ∃ q', lts.Tr q (.env e) q' ∧ toEscState q' = (toEscState q).withState s'

namespace AtomicSystem

variable {S : Type u} {A : Type v} {E : Type w} {Q : Type u'}
variable {envLTS : Cslib.LTS S E} {D : S → A → Disposition} {T : S → A → S}

/-- Underlying system state `s ∈ S` of a state `q` in an atomic system. -/
def sysState (M : AtomicSystem envLTS D T Q) (q : Q) : S :=
  (M.toEscState q).state

/-- Extracts the agent action committed by an atomic label: `T(·, a)` fires if and only if the
disposition is `Allow`. -/
def committedAction : AtomicLabel A E → Option A
  | .agent a .allow => some a
  | .agent _ .refuse => none
  | .agent _ .escalate => none
  | .env _ => none

@[simp]
theorem committedAction_agent_allow (a : A) :
    committedAction (E := E) (.agent a .allow) = some a := by rfl

@[simp]
theorem committedAction_agent_refuse (a : A) :
    committedAction (E := E) (.agent a .refuse) = none := by rfl

@[simp]
theorem committedAction_agent_escalate (a : A) :
    committedAction (E := E) (.agent a .escalate) = none := by rfl

@[simp]
theorem committedAction_env (e : E) :
    committedAction (A := A) (.env e) = none := by rfl

/-- Projection identity relating `AtomicSystem.sysState` and `toEscState`. -/
@[simp]
theorem sysState_eq (M : AtomicSystem envLTS D T Q) (q : Q) :
    M.sysState q = (M.toEscState q).state := by rfl

/-- Admissibility preservation for an atomic decision boundary system: no trace ever commits
`T(·, a)` in a state where `adm s a = false` (`def:admpres`, `thm:main`(ii)). -/
def PreservesAdmissibility (M : AtomicSystem envLTS D T Q) (adm : S → A → Bool) : Prop :=
  PreservesAdmissibilityOn M.lts M.sysState committedAction adm

/-- Applying `AtomicSystem.PreservesAdmissibility` to a committed transition in a trace. -/
theorem PreservesAdmissibility.apply {M : AtomicSystem envLTS D T Q} {adm : S → A → Bool}
    (h : M.PreservesAdmissibility adm) {σ : ExecutionTrace M.lts} {q q' : Q} {a : A}
    (hocc : σ.OccursIn q (.agent a .allow) q') :
    adm (M.sysState q) a = true :=
  PreservesAdmissibilityOn.apply h hocc rfl

/-- Every atomic decision boundary system with a consistent decision function `D` preserves
admissibility across all finite execution traces (`thm:main`(ii)). -/
theorem preservesAdmissibility_of_consistent (M : AtomicSystem envLTS D T Q)
    {adm : S → A → Bool} (hcons : DecisionConsistent adm D) :
    M.PreservesAdmissibility adm := by
  rw [PreservesAdmissibility, preservesAdmissibilityOn_iff_forall_tr]
  intro q q' μ a htr hact
  cases μ with
  | agent a' d =>
    cases d with
    | allow =>
      simp only [committedAction, Option.some.injEq] at hact
      subst hact
      have hpair := M.agent_tr_sound q a' .allow q' htr
      have hD : D (M.toEscState q).state a' = .allow := by
        have hfst := congrArg Prod.fst hpair
        simpa [atomicBoundary_fst] using hfst.symm
      exact hcons.allow_imp_adm (M.toEscState q).state a' hD
    | refuse => simp [committedAction] at hact
    | escalate => simp [committedAction] at hact
  | env _ => simp [committedAction] at hact

/-- If an agent acts in an atomic system before an environment action (in state `q` with
`D(s, a) = Allow`), the single atomic step commits `T(s, a)` from `s` (`main.tex:762-765`). -/
theorem step_of_allow (M : AtomicSystem envLTS D T Q) (q : Q) (a : A)
    (hD : D (M.sysState q) a = .allow) :
    ∃ q', M.lts.Tr q (.agent a .allow) q' ∧
      M.toEscState q' = (M.toEscState q).withState (T (M.sysState q) a) := by
  obtain ⟨q', htr⟩ := M.agent_tr_exists q a
  rw [show D (M.toEscState q).state a = .allow from hD] at htr
  have hpair := M.agent_tr_sound q a .allow q' htr
  rw [atomicBoundary_of_allow hD] at hpair
  exact ⟨q', htr, congrArg Prod.snd hpair⟩

/-- If an agent acts in an atomic system in an inadmissible state `q` (`adm s a = false`), no
committed transition `.agent a .allow` is enabled, and the atomic step leaves `sysState` unchanged
(`main.tex:767-772`). -/
theorem no_commit_of_not_adm (M : AtomicSystem envLTS D T Q)
    {adm : S → A → Bool} (hcons : DecisionConsistent adm D)
    {q : Q} {a : A} (hnot : adm (M.sysState q) a = false) :
    (∀ q', ¬ M.lts.Tr q (.agent a .allow) q') ∧
    (∀ d q', M.lts.Tr q (.agent a d) q' → M.sysState q' = M.sysState q) := by
  constructor
  · intro q' htr
    have hpair := M.agent_tr_sound q a .allow q' htr
    have hD : D (M.sysState q) a = .allow := by
      have hfst := congrArg Prod.fst hpair
      simpa [sysState, atomicBoundary_fst] using hfst.symm
    exact hcons.not_adm_imp_ne_allow (M.sysState q) a hnot hD
  · intro d q' htr
    have hpair := M.agent_tr_sound q a d q' htr
    rcases hcons.refuse_or_escalate_of_not_adm hnot with hR | hE
    · rw [atomicBoundary_of_refuse hR] at hpair
      have hsnd : M.toEscState q' = M.toEscState q := congrArg Prod.snd hpair
      simp [sysState, hsnd]
    · rw [atomicBoundary_of_escalate hE] at hpair
      have hsnd : M.toEscState q' = (M.toEscState q).addPending ((M.toEscState q).state, a) :=
        congrArg Prod.snd hpair
      simp [sysState, hsnd]

end AtomicSystem

/-- Canonical atomic decision boundary LTS on `EscalationState S A` (`def:atomic`). -/
def canonicalAtomicLTS {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S) :
    Cslib.LTS (EscalationState S A) (AtomicLabel A E) where
  Tr sHat μ sHat' :=
    match μ with
    | .agent a d => (d, sHat') = atomicBoundary D T sHat a
    | .env e => envLTS.Tr sHat.state e sHat'.state ∧ sHat'.pending = sHat.pending

/-- The canonical `AtomicSystem` instance on `EscalationState S A`. -/
def canonicalAtomicSystem {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S) :
    AtomicSystem envLTS D T (EscalationState S A) where
  lts := canonicalAtomicLTS envLTS D T
  toEscState := id
  agent_tr_sound := fun _ _ _ _ h ↦ h
  agent_tr_exists := fun sHat a ↦ by
    refine ⟨(atomicBoundary D T sHat a).2, ?_⟩
    change (D sHat.state a, (atomicBoundary D T sHat a).2) = atomicBoundary D T sHat a
    exact Prod.ext (atomicBoundary_fst D T sHat a).symm rfl
  env_tr_sound := fun _ _ _ h ↦ h
  env_tr_exists := fun sHat e s' htr ↦ ⟨sHat.withState s', ⟨htr, rfl⟩, rfl⟩

@[simp]
theorem canonicalAtomicSystem_toEscState {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S)
    (sHat : EscalationState S A) :
    (canonicalAtomicSystem envLTS D T).toEscState sHat = sHat := by rfl

/-- Underlying system state of `canonicalAtomicSystem` equals `sHat.state`. -/
theorem canonicalAtomicSystem_sysState {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S)
    (sHat : EscalationState S A) :
    (canonicalAtomicSystem envLTS D T).sysState sHat = sHat.state := by rfl

/-- Characterization of agent transitions in `canonicalAtomicSystem`. -/
theorem canonicalAtomicSystem_agent_tr_iff {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S)
    (sHat sHat' : EscalationState S A) (a : A) (d : Disposition) :
    (canonicalAtomicSystem envLTS D T).lts.Tr sHat (.agent a d) sHat' ↔
      (d, sHat') = atomicBoundary D T sHat a := Iff.rfl

/-! ### Split Evaluation Systems (`def:split`, `asm:env`, `rem:scope`) -/

/-- Transition labels of a split evaluation system: separate decision transitions `dec(a)`,
execution transitions `exec(a)`, and environment actions `e ∈ A_env` (`def:split`). -/
inductive SplitLabel (A : Type u) (E : Type v) : Type (max u v) where
  /-- Decision transition `dec(a)` evaluating `D(s, a)` and recording its disposition. -/
  | dec (a : A)
  /-- Execution transition `exec(a)` applying `T(s*, a)` contingent on recorded `Allow`. -/
  | exec (a : A)
  /-- Environment transition `e ∈ A_env` potentially interleaving between `dec` and `exec`. -/
  | env (e : E)
  deriving DecidableEq, Repr

/-- A split evaluation system over state space `S`, agent actions `A`, environment transitions
`envLTS`, decision function `D`, and transition function `T`, satisfying Definition 3.7
(`def:split`) and the Environment Model Assumption 2.6 (`asm:env`). -/
structure SplitSystem {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S) (Q : Type u') where
  /-- The underlying labeled transition system. -/
  lts : Cslib.LTS Q (SplitLabel A E)
  /-- Projection extracting the current underlying system state `s ∈ S`. -/
  sysState : Q → S
  /-- Clean (no pending decision) embedding of underlying system states into `Q`. -/
  embed : S → Q
  /-- The currently recorded `(action, disposition)` pair, if any. -/
  recorded : Q → Option (A × Disposition)
  /-- `embed s` has underlying state `s`. -/
  sysState_embed : ∀ s, sysState (embed s) = s
  /-- Definition 3.7(1) & Assumption 2.6(iii): from `embed s`, `dec(a)` transitions to an
  intermediate state `qD` with underlying state `s` recording `(a, D s a)`. -/
  dec_exists : ∀ s a,
    ∃ qD, lts.Tr (embed s) (.dec a) qD ∧ sysState qD = s ∧ recorded qD = some (a, D s a)
  /-- Every `dec(a)` transition preserves `sysState` and records `D (sysState q) a`. -/
  dec_sound : ∀ q a q',
    lts.Tr q (.dec a) q' → sysState q' = sysState q ∧ recorded q' = some (a, D (sysState q) a)
  /-- Definition 3.7(2) & Assumption 2.6(i)–(ii): any enabled environment action `e` can
  interleave from any state `q`, mutating `sysState` while preserving `recorded`. -/
  env_interleave : ∀ q e s',
    envLTS.Tr (sysState q) e s' →
      ∃ q', lts.Tr q (.env e) q' ∧ sysState q' = s' ∧ recorded q' = recorded q
  /-- Every environment transition corresponds to `envLTS` and preserves `recorded`. -/
  env_sound : ∀ q e q',
    lts.Tr q (.env e) q' →
      envLTS.Tr (sysState q) e (sysState q') ∧ recorded q' = recorded q
  /-- Definition 3.7(3): whenever `(a, Allow)` is recorded, `exec(a)` can fire and commit
  `T (sysState q) a`. -/
  exec_exists : ∀ q a,
    recorded q = some (a, .allow) →
      ∃ q', lts.Tr q (.exec a) q' ∧ sysState q' = T (sysState q) a
  /-- Every `exec(a)` transition requires recorded `(a, Allow)` and applies `T (sysState q) a`. -/
  exec_sound : ∀ q a q',
    lts.Tr q (.exec a) q' →
      recorded q = some (a, .allow) ∧ sysState q' = T (sysState q) a

namespace SplitSystem

variable {S : Type u} {A : Type v} {E : Type w} {Q : Type u'}
variable {envLTS : Cslib.LTS S E} {D : S → A → Disposition} {T : S → A → S}

/-- Extracts the agent action committed by a split label: only `exec(a)` commits `T(·, a)`. -/
def committedAction : SplitLabel A E → Option A
  | .dec _ => none
  | .exec a => some a
  | .env _ => none

@[simp]
theorem committedAction_dec (a : A) :
    committedAction (E := E) (.dec a) = none := by rfl

@[simp]
theorem committedAction_exec (a : A) :
    committedAction (E := E) (.exec a) = some a := by rfl

@[simp]
theorem committedAction_env (e : E) :
    committedAction (A := A) (.env e) = none := by rfl

/-- Admissibility preservation at execution time for a split evaluation system (`def:admpres`). -/
def PreservesAdmissibility (M : SplitSystem envLTS D T Q) (adm : S → A → Bool) : Prop :=
  PreservesAdmissibilityOn M.lts M.sysState committedAction adm

/-- Applying `SplitSystem.PreservesAdmissibility` to an `exec(a)` transition in a trace. -/
theorem PreservesAdmissibility.apply {M : SplitSystem envLTS D T Q} {adm : S → A → Bool}
    (h : M.PreservesAdmissibility adm) {σ : ExecutionTrace M.lts} {q q' : Q} {a : A}
    (hocc : σ.OccursIn q (.exec a) q') :
    adm (M.sysState q) a = true :=
  PreservesAdmissibilityOn.apply h hocc rfl

/-- Step-level characterization of `SplitSystem.PreservesAdmissibility`. -/
theorem preservesAdmissibility_iff_forall_exec (M : SplitSystem envLTS D T Q)
    (adm : S → A → Bool) :
    M.PreservesAdmissibility adm ↔
      ∀ q q' a, M.lts.Tr q (.exec a) q' → adm (M.sysState q) a = true := by
  rw [PreservesAdmissibility, preservesAdmissibilityOn_iff_forall_tr]
  constructor
  · intro h q q' a htr
    exact h q q' (.exec a) a htr rfl
  · intro h q q' μ a htr hact
    cases μ with
    | dec _ => simp [committedAction] at hact
    | env _ => simp [committedAction] at hact
    | exec a' =>
      simp only [committedAction, Option.some.injEq] at hact
      subst hact
      exact h q q' a' htr

/-- Evaluation-time admissibility for a split evaluation system: every decision transition
`dec(a)` whose recorded outcome is `Allow` originates in an admissible state (`cor:execprop`). -/
def PreservesEvalAdmissibility (M : SplitSystem envLTS D T Q) (adm : S → A → Bool) : Prop :=
  ∀ (σ : ExecutionTrace M.lts) (q q' : Q) (a : A),
    σ.OccursIn q (.dec a) q' → M.recorded q' = some (a, .allow) → adm (M.sysState q) a = true

/-- Every split system with a consistent decision function satisfies evaluation-time
admissibility (`cor:execprop`). -/
theorem preservesEvalAdmissibility_of_consistent (M : SplitSystem envLTS D T Q)
    {adm : S → A → Bool} (hcons : DecisionConsistent adm D) :
    M.PreservesEvalAdmissibility adm := by
  intro σ q q' a hocc hrec
  have htr := ExecutionTrace.tr_of_occursIn hocc
  have ⟨_, hrec'⟩ := M.dec_sound q a q' htr
  rw [hrec'] at hrec
  have hD : D (M.sysState q) a = .allow := by
    injection hrec with hpair
    exact congrArg Prod.snd hpair
  exact hcons.allow_imp_adm (M.sysState q) a hD

/-- Multi-step interleaving (`def:split`(2)): any finite sequence of `k ≥ 0` environment
transitions `s —e₁⋯eₖ→ s*` can interleave from any split-system state `q` with `sysState q = s`
while preserving the recorded decision. -/
theorem env_interleave_mTr (M : SplitSystem envLTS D T Q) {q : Q} {es : List E} {s' : S}
    (hmtr : envLTS.MTr (M.sysState q) es s') :
    ∃ q', M.lts.MTr q (es.map SplitLabel.env) q' ∧
      M.sysState q' = s' ∧ M.recorded q' = M.recorded q := by
  generalize hs : M.sysState q = s at hmtr
  induction hmtr generalizing q with
  | refl =>
    exact ⟨q, Cslib.LTS.MTr.refl, hs, rfl⟩
  | @stepL s₁ e s₂ es' s₃ htr hrest ih =>
    rw [← hs] at htr
    obtain ⟨q₁, hstep, hs₁, hrec₁⟩ := M.env_interleave q e s₂ htr
    obtain ⟨q₂, hmtr', hs₂, hrec₂⟩ := ih hs₁
    exact ⟨q₂, Cslib.LTS.MTr.stepL hstep hmtr', hs₂, hrec₂.trans hrec₁⟩

end SplitSystem

/-- Reachable state space for the canonical split evaluation system: either an `idle` state `s`,
or a `decided` intermediate state carrying the evaluation state `sEval`, the current state `sCur`,
the evaluated action `a`, and the reachability witness `envLTS.CanReach sEval sCur`. -/
inductive CanonicalSplitState {S : Type u} {E : Type w}
    (envLTS : Cslib.LTS S E) (A : Type v) : Type (max u v) where
  /-- Clean state `s ∈ S` with no pending recorded decision. -/
  | idle (s : S)
  /-- Intermediate state after evaluating `dec(a)` in `sEval` and zero or more environment steps
  reaching `sCur`. -/
  | decided (sEval sCur : S) (a : A) (hReach : envLTS.CanReach sEval sCur)

namespace CanonicalSplitState

variable {S : Type u} {A : Type v} {E : Type w} {envLTS : Cslib.LTS S E}

/-- Current underlying system state of a `CanonicalSplitState`. -/
def sysState : CanonicalSplitState envLTS A → S
  | .idle s => s
  | .decided _ sCur _ _ => sCur

/-- Currently recorded `(action, disposition)` pair under decision function `D`. -/
def recorded (D : S → A → Disposition) : CanonicalSplitState envLTS A → Option (A × Disposition)
  | .idle _ => none
  | .decided sEval _ a _ => some (a, D sEval a)

end CanonicalSplitState

private theorem canReach_stepR {S : Type u} {E : Type w} {envLTS : Cslib.LTS S E}
    {s₁ s₂ s₃ : S} {e : E} (h : envLTS.CanReach s₁ s₂) (htr : envLTS.Tr s₂ e s₃) :
    envLTS.CanReach s₁ s₃ := by
  rcases h with ⟨es, hmtr⟩
  exact ⟨es ++ [e], hmtr.stepR envLTS htr⟩

/-- Canonical split evaluation LTS on `CanonicalSplitState envLTS A` (`def:split`). -/
def canonicalSplitLTS {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S) :
    Cslib.LTS (CanonicalSplitState envLTS A) (SplitLabel A E) where
  Tr q μ q' :=
    match μ with
    | .dec a =>
      q' = CanonicalSplitState.decided q.sysState q.sysState a
        (Cslib.LTS.CanReach.refl envLTS q.sysState)
    | .env e =>
      match q with
      | .idle s => ∃ s', envLTS.Tr s e s' ∧ q' = .idle s'
      | .decided sEval sCur a hReach =>
        ∃ (s' : S) (htr : envLTS.Tr sCur e s'),
          q' = .decided sEval s' a (canReach_stepR hReach htr)
    | .exec a =>
      match q with
      | .idle _ => False
      | .decided sEval sCur a' _ =>
        a' = a ∧ D sEval a = .allow ∧ q' = .idle (T sCur a)

/-- The canonical `SplitSystem` instance realizing Definition 3.7 and Assumption 2.6. -/
def canonicalSplitSystem {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition) (T : S → A → S) :
    SplitSystem envLTS D T (CanonicalSplitState envLTS A) where
  lts := canonicalSplitLTS envLTS D T
  sysState := CanonicalSplitState.sysState
  embed := CanonicalSplitState.idle
  recorded := CanonicalSplitState.recorded D
  sysState_embed := fun _ ↦ rfl
  dec_exists := fun s a ↦
    ⟨.decided s s a (Cslib.LTS.CanReach.refl envLTS s), rfl, rfl, rfl⟩
  dec_sound := fun q a q' h ↦ by
    subst h
    exact ⟨rfl, rfl⟩
  env_interleave := fun q e s' htr ↦ by
    cases q with
    | idle s =>
      exact ⟨.idle s', ⟨s', htr, rfl⟩, rfl, rfl⟩
    | decided sEval sCur a hReach =>
      exact ⟨.decided sEval s' a (canReach_stepR hReach htr), ⟨s', htr, rfl⟩, rfl, rfl⟩
  env_sound := fun q e q' h ↦ by
    cases q with
    | idle s =>
      rcases h with ⟨s', htr, rfl⟩
      exact ⟨htr, rfl⟩
    | decided sEval sCur a hReach =>
      rcases h with ⟨s', htr, rfl⟩
      exact ⟨htr, rfl⟩
  exec_exists := fun q a hrec ↦ by
    cases q with
    | idle s => simp [CanonicalSplitState.recorded] at hrec
    | decided sEval sCur a' hReach =>
      simp only [CanonicalSplitState.recorded, Option.some.injEq, Prod.mk.injEq] at hrec
      rcases hrec with ⟨rfl, hD⟩
      exact ⟨.idle (T sCur a'), ⟨rfl, hD, rfl⟩, rfl⟩
  exec_sound := fun q a q' h ↦ by
    cases q with
    | idle s => exact False.elim h
    | decided sEval sCur a' hReach =>
      rcases h with ⟨rfl, hD, rfl⟩
      exact ⟨by simp [CanonicalSplitState.recorded, hD], rfl⟩

/-- Exact characterization of admissibility preservation for `canonicalSplitSystem`: admissibility
is preserved on all traces if and only if every state reachable from an `Allow`-evaluated state
via environment actions remains admissible for that action. -/
theorem canonicalSplitSystem_preservesAdmissibility_iff
    {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (adm : S → A → Bool)
    (D : S → A → Disposition) (T : S → A → S) :
    (canonicalSplitSystem envLTS D T).PreservesAdmissibility adm ↔
      ∀ sEval sCur a, envLTS.CanReach sEval sCur → D sEval a = .allow → adm sCur a = true := by
  rw [SplitSystem.PreservesAdmissibility, preservesAdmissibilityOn_iff_forall_tr]
  constructor
  · intro hpres sEval sCur a hReach hD
    have htr : (canonicalSplitSystem envLTS D T).lts.Tr
        (.decided sEval sCur a hReach) (.exec a) (.idle (T sCur a)) := ⟨rfl, hD, rfl⟩
    exact hpres (.decided sEval sCur a hReach) (.idle (T sCur a)) (.exec a) a htr rfl
  · intro hreach q q' μ a htr hact
    cases μ with
    | dec _ => simp [SplitSystem.committedAction] at hact
    | env _ => simp [SplitSystem.committedAction] at hact
    | exec a' =>
      simp only [SplitSystem.committedAction, Option.some.injEq] at hact
      subst hact
      cases q with
      | idle _ => exact False.elim htr
      | decided sEval sCur a'' hReach =>
        rcases htr with ⟨rfl, hD, rfl⟩
        exact hreach sEval sCur a'' hReach hD

/-- Remark 5.2 (`rem:scope`, `main.tex:794-797`): in a sequential environment where no
environment transitions occur, the canonical split evaluation system preserves admissibility
whenever `D` is consistent with `adm`. -/
theorem canonicalSplitSystem_preservesAdmissibility_of_sequential
    {S : Type u} {A : Type v} {E : Type w}
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool}
    {D : S → A → Disposition} {T : S → A → S}
    (hseq : ∀ s e s', ¬ envLTS.Tr s e s')
    (hcons : DecisionConsistent adm D) :
    (canonicalSplitSystem envLTS D T).PreservesAdmissibility adm := by
  rw [canonicalSplitSystem_preservesAdmissibility_iff]
  intro sEval sCur a hReach hD
  rcases hReach with ⟨es, hmtr⟩
  cases hmtr with
  | refl => exact hcons.allow_imp_adm sEval a hD
  | stepL hstep _ => exact False.elim (hseq _ _ _ hstep)

/-! ### Supervisor Resolution Function (`def:resolve`) -/

/-- Binary dispositions `{Allow, Refuse}` available to an external supervisor resolving a pending
escalated request (`def:resolve`). -/
inductive ResolutionDisposition : Type where
  /-- Approve and execute the pending request in the current state `s_t`. -/
  | allow
  /-- Reject and remove the pending request without firing `T`. -/
  | refuse
  deriving DecidableEq, Repr

/-- Canonical embedding of supervisor resolution dispositions into `Disposition`. -/
def ResolutionDisposition.toDisposition : ResolutionDisposition → Disposition
  | .allow => .allow
  | .refuse => .refuse

@[simp]
theorem ResolutionDisposition.toDisposition_allow :
    ResolutionDisposition.allow.toDisposition = .allow := by rfl

@[simp]
theorem ResolutionDisposition.toDisposition_refuse :
    ResolutionDisposition.refuse.toDisposition = .refuse := by rfl

/-- Consistency of a supervisor resolution decision function `DSup : S → A → ResolutionDisposition`
with `adm`, defined via `DecisionConsistent` (`def:decfun`, `def:resolve`). -/
def ResolutionConsistent {S : Type u} {A : Type v}
    (adm : S → A → Bool) (DSup : S → A → ResolutionDisposition) : Prop :=
  DecisionConsistent adm (fun s a ↦ (DSup s a).toDisposition)

/-- A binary supervisor decision function is consistent with `adm` if and only if it returns
`Allow` precisely on admissible `(s, a)` pairs. -/
theorem resolutionConsistent_iff {S : Type u} {A : Type v}
    {adm : S → A → Bool} {DSup : S → A → ResolutionDisposition} :
    ResolutionConsistent adm DSup ↔ ∀ s a, DSup s a = .allow ↔ adm s a = true := by
  constructor
  · intro h s a
    have hne : (DSup s a).toDisposition ≠ .escalate := by
      cases DSup s a <;> simp [ResolutionDisposition.toDisposition]
    have hiff := h.allow_iff_adm_of_ne_escalate hne
    cases hD : DSup s a <;>
      simpa [ResolutionDisposition.toDisposition, hD] using hiff
  · intro h
    refine DecisionConsistent.of_allow_refuse ?_ ?_
    · intro s a hD
      cases hSup : DSup s a with
      | allow => exact (h s a).mp hSup
      | refuse => simp [ResolutionDisposition.toDisposition, hSup] at hD
    · intro s a hD
      cases hSup : DSup s a with
      | allow => simp [ResolutionDisposition.toDisposition, hSup] at hD
      | refuse =>
        cases hadm : adm s a with
        | false => rfl
        | true =>
          have hallow := (h s a).mpr hadm
          rw [hSup] at hallow
          exact ResolutionDisposition.noConfusion hallow

/-- The partial supervisor resolution function
`resolve : Ŝ × (S × A) × {Allow, Refuse} ⇀ Ŝ` (`def:resolve`). It returns `none` (undefined /
protocol error) when `req ∉ sHat.pending`, and updates `(s_t, P)` via `(eq:res-allow)` or
`(eq:res-refuse)` when `req ∈ sHat.pending`. -/
noncomputable def resolve {S : Type u} {A : Type v}
    (T : S → A → S) (sHat : EscalationState S A) (req : S × A) (d : ResolutionDisposition) :
    Option (EscalationState S A) := by
  classical
  exact if req ∈ sHat.pending then
    match d with
    | .allow => some (sHat.removePendingWithState (T sHat.state req.2) req)
    | .refuse => some (sHat.removePendingWithState sHat.state req)
  else
    none

/-- Equation `(eq:res-allow)`: resolving a pending request `(s_orig, a) ∈ P` with `Allow` fires
`T(s_t, a)` in the current state `s_t` and removes `(s_orig, a)` from `P`. -/
theorem resolve_allow_of_mem {S : Type u} {A : Type v}
    (T : S → A → S) (sHat : EscalationState S A) (sOrig : S) (a : A)
    (hmem : (sOrig, a) ∈ sHat.pending) :
    resolve T sHat (sOrig, a) .allow =
      some (sHat.removePendingWithState (T sHat.state a) (sOrig, a)) := by
  unfold resolve
  simp [hmem]

/-- Equation `(eq:res-refuse)`: resolving a pending request `(s_orig, a) ∈ P` with `Refuse` leaves
`s_t` unchanged and removes `(s_orig, a)` from `P`. -/
theorem resolve_refuse_of_mem {S : Type u} {A : Type v}
    (T : S → A → S) (sHat : EscalationState S A) (sOrig : S) (a : A)
    (hmem : (sOrig, a) ∈ sHat.pending) :
    resolve T sHat (sOrig, a) .refuse =
      some (sHat.removePendingWithState sHat.state (sOrig, a)) := by
  unfold resolve
  simp [hmem]

/-- Protocol error guard (`main.tex:539-541`): `resolve` is undefined (`none`) when `req ∉ P`. -/
theorem resolve_eq_none_of_not_mem {S : Type u} {A : Type v}
    (T : S → A → S) (sHat : EscalationState S A) (req : S × A) (d : ResolutionDisposition)
    (hnot : req ∉ sHat.pending) :
    resolve T sHat req d = none := by
  unfold resolve
  simp [hnot]

/-- `resolve` is defined (`isSome`) if and only if the request belongs to the pending set `P`. -/
theorem resolve_isSome_iff {S : Type u} {A : Type v}
    (T : S → A → S) (sHat : EscalationState S A) (req : S × A) (d : ResolutionDisposition) :
    (resolve T sHat req d).isSome ↔ req ∈ sHat.pending := by
  unfold resolve
  by_cases hmem : req ∈ sHat.pending <;> cases d <;> simp [hmem]

end Papers.arxiv_2604_17511
