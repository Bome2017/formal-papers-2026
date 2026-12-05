module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Amorim, Paul Gazzillo, Max Taylor,
   Lance Joneckis, "From High-Level Types to Low-Level Monitors: Synthesizing Verified Runtime
   Checkers for MAVLink", arXiv:2604.03886, https://arxiv.org/abs/2604.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Cslib.Foundations.Semantics.LTS.TraceEq
public import Papers.arxiv_2604_03886.Translation
import Mathlib.Tactic.Ext

/-!
# Platum Synthesized C FSM Monitor Semantics and Correctness Guarantees

Formalizes the flat C Finite State Machine (FSM) monitor runtime, `Cslib.LTS` operational
semantics, pre-filter stage, and structural/trace correctness theorems from Sections 4.2--4.3
of Platum (`arXiv:2604.03886`, `main.tex:584-641`).

## Main definitions

- `MonitorConfig`, `ObservedMsg`, `IRAction`: monitor configuration `(stateId, ctx)`, observed
  MAVLink messages, and `Cslib.HasTau`-equipped IR actions.
- `SynthesizedTransition`, `SynthesizedState`, `SynthesizedMonitor`, `synthesizeMonitor`:
  direct synthesis of flat C guard/update FSMs from `IRGraph`.
- `irLTS`, `irFlatLTS`, `monitorLTS`: `Cslib.LTS` operational semantics for IR graphs and
  synthesized monitors.
- `monitorInit`, `monitorStepComm`, `monitorStep`, `monitorRun`: executable monitor functions.
- `preFilterStep`, `preFilterRun`: O(1) telemetry pre-filter stage (`main.tex:627-628`).

## Main results

- `monitorLTS_deterministic`, `irFlatLTS_deterministic`: determinism (`Cslib.LTS.Deterministic`)
  implied by Check 1 (`main.tex:418`).
- `irLTS_validConfig_mTrInv`, `monitorLTS_validConfig_mTrInv`: closedness / absence of undefined
  state transitions (`Cslib.LTS.MTrInv`) implied by Check 4 (`main.tex:474, 634`).
- `monitorStepComm_refinement_sound`, `monitorStep_refinement_sound`: refinement soundness
  preventing acceptance of invalid payloads (`main.tex:634`).
- `monitorLTS_reachable_progress`: structural progress (`main.tex:462, 634`) implied by Check 3.
- `resolveInternal_quiescent_of_acyclic`: bounded-step termination of internal (`ε`) reduction
  implied by `ε`-acyclicity / Check 2 (`main.tex:452-457, 625`).
- `monitorRun_trace_sound`, `monitorLTS_traceEq_irFlatLTS`: end-to-end trace soundness
  (`Cslib.LTS.SMTr`) and exact `Cslib.LTS.TraceEq` on flat deterministic graphs
  (`main.tex:631-634`).
- `preFilterRun_eq_monitorRun_filter`: pre-filter transparency (`main.tex:628`).
-/

public section

namespace Papers.arxiv_2604_03886

/-- Runtime state of the synthesized C monitor (`monitor_t`: `mon->state` and `mon->ctx`,
`main.tex:584, 594`). -/
@[ext]
structure MonitorConfig : Type where
  /-- Current FSM state identifier (`mon->state`). -/
  stateId : StateId
  /-- Persistent monitor context variable store (`mon->ctx`). -/
  ctx : Env

/-- Decoded incoming MAVLink message observed at the GCS/UAV proxy boundary
(`main.tex:586, 599-601`). -/
@[ext]
structure ObservedMsg : Type where
  /-- Sending participant identifier. -/
  sender : Participant
  /-- Receiving participant identifier. -/
  receiver : Participant
  /-- Message label (`msg->msgid`). -/
  label : Label
  /-- Decoded payload field valuation (`payload.*`). -/
  payload : Env

/-- Action type for the full IR graph LTS, distinguishing internal (`τ`) recursion steps from
observable MAVLink messages. -/
inductive IRAction : Type where
  /-- Internal non-communicating (`ε` / `"RECUR"`) step. -/
  | tau : IRAction
  /-- Observable MAVLink message interaction. -/
  | msg (m : ObservedMsg) : IRAction

/-- `Cslib.HasTau` instance registering `IRAction.tau` as the silent action `τ`. -/
instance instHasTauIRAction : Cslib.HasTau IRAction where
  τ := .tau

/-- Predicate stating that a monitor configuration's state ID is defined in `P`. -/
def validConfig (P : IRGraph) (cfg : MonitorConfig) : Prop :=
  cfg.stateId ∈ P.stateIds

/-! ### Synthesized Flat C FSM Representation (`main.tex:584-617`) -/

/-- Transition edge in the synthesized flat C monitor with compiled C guard and context
updates. -/
@[ext]
structure SynthesizedTransition : Type where
  /-- Communication or internal transition kind. -/
  kind : TransitionKind
  /-- Message label or `"RECUR"`. -/
  label : Label
  /-- Compiled C boolean guard expression (`\mathcal{T}(\phi, \Gamma)`). -/
  guard : CBoolExpr
  /-- Compiled C context variable update assignments (`mon->ctx.v = ...`). -/
  ctxUpdates : List (String × CArithExpr)
  /-- Target state identifier. -/
  target : StateId
  deriving DecidableEq, Repr

/-- State case in the synthesized flat C switch FSM. -/
@[ext]
structure SynthesizedState : Type where
  /-- State identifier (`case STATE_...`). -/
  id : StateId
  /-- Whether this state is terminal (`End`). -/
  isEnd : Bool
  /-- Outgoing compiled transitions. -/
  transitions : List SynthesizedTransition
  deriving DecidableEq, Repr

/-- Flat, allocation-free C Finite State Machine synthesized from a Platum IR graph. -/
@[ext]
structure SynthesizedMonitor : Type where
  /-- Entry state identifier (`STATE_IDLE_0`). -/
  entry : StateId
  /-- List of compiled switch-case states. -/
  states : List SynthesizedState
  deriving DecidableEq, Repr

/-- Apply compiled C context updates against `(ρPayload, ρCtx)`. -/
def applyCUpdates (ρPayload ρCtx : Env) : List (String × CArithExpr) → Env
  | [] => ρCtx
  | (x, e) :: rest =>
    updateEnv (applyCUpdates ρPayload ρCtx rest) x (evalCArith ρPayload ρCtx e)

@[simp] theorem applyCUpdates_nil (ρPayload ρCtx : Env) :
    applyCUpdates ρPayload ρCtx [] = ρCtx := by rfl

@[simp] theorem applyCUpdates_cons (ρPayload ρCtx : Env) (x : String) (e : CArithExpr)
    (rest : List (String × CArithExpr)) :
    applyCUpdates ρPayload ρCtx ((x, e) :: rest) =
      updateEnv (applyCUpdates ρPayload ρCtx rest) x (evalCArith ρPayload ρCtx e) := by rfl

/-- Evaluating compiled C context updates equals evaluating source IR context updates under
`mergedEnv`. -/
theorem applyCUpdates_translate (Γ : VarContext) (updates : List (String × ArithExpr))
    (ρPayload ρCtx : Env) :
    applyCUpdates ρPayload ρCtx (updates.map fun p ↦ (p.1, translateArith Γ p.2)) =
      applyUpdates (mergedEnv Γ ρPayload ρCtx) ρCtx updates := by
  induction updates with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨x, e⟩
    simp [ih, evalCArith_translateArith]

/-- Compile an `IRTransition` into a `SynthesizedTransition` using `\mathcal{T}`. -/
def synthesizeTransition (t : IRTransition) : SynthesizedTransition :=
  let Γ : VarContext := { localVars := t.payloadVars }
  { kind := t.kind,
    label := t.label,
    guard := translateProp Γ t.guard,
    ctxUpdates := t.ctxUpdates.map fun p ↦ (p.1, translateArith Γ p.2),
    target := t.target }

/-- Compile an `IRState` into a `SynthesizedState`. -/
def synthesizeState (s : IRState) : SynthesizedState :=
  { id := s.id, isEnd := s.isEnd, transitions := s.transitions.map synthesizeTransition }

/-- Synthesize a flat C FSM monitor from an IR graph `P`. -/
def synthesizeMonitor (P : IRGraph) : SynthesizedMonitor :=
  { entry := P.entry, states := P.states.map synthesizeState }

/-- Look up a compiled state by identifier in `M`. -/
def SynthesizedMonitor.findState (M : SynthesizedMonitor) (sid : StateId) :
    Option SynthesizedState :=
  M.states.find? fun s ↦ s.id == sid

/-- `synthesizeMonitor` commutes with `findState`. -/
theorem synthesizeMonitor_findState (P : IRGraph) (sid : StateId) :
    (synthesizeMonitor P).findState sid = (P.findState sid).map synthesizeState := by
  rcases P with ⟨entry, states⟩
  unfold synthesizeMonitor SynthesizedMonitor.findState
  rw [IRGraph.findState_mk]
  dsimp only
  induction states with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : s.id = sid
    · have hb : (s.id == sid) = true := beq_iff_eq.mpr h
      simp [synthesizeState, hb]
    · have hb : (s.id == sid) = false := beq_eq_false_iff_ne.mpr h
      simp [synthesizeState, hb, ih]

/-! ### `Cslib.LTS` Operational Semantics of IR Graphs -/

/-- Full `Cslib.LTS` operational semantics of an IR graph `P`, with observable MAVLink message
transitions and silent `τ` internal recursion transitions. -/
def irLTS (P : IRGraph) : Cslib.LTS MonitorConfig IRAction where
  Tr cfg act cfg' :=
    match act with
    | .msg m =>
      ∃ s ∈ P.states, s.id = cfg.stateId ∧
        ∃ t ∈ s.transitions,
          t.kind = .comm m.sender m.receiver ∧
          t.label = m.label ∧
          evalRefProp (mergedEnv { localVars := t.payloadVars } m.payload cfg.ctx) t.guard = true ∧
          cfg'.stateId = t.target ∧
          cfg'.ctx =
            applyUpdates (mergedEnv { localVars := t.payloadVars } m.payload cfg.ctx)
              cfg.ctx t.ctxUpdates
    | .tau =>
      ∃ s ∈ P.states, s.id = cfg.stateId ∧
        ∃ t ∈ s.transitions,
          t.kind = .internal ∧
          t.payloadVars = [] ∧
          evalRefProp cfg.ctx t.guard = true ∧
          cfg'.stateId = t.target ∧
          cfg'.ctx = applyUpdates cfg.ctx cfg.ctx t.ctxUpdates

/-- Flat `Cslib.LTS` operational semantics of an IR graph `P` over observable messages. -/
def irFlatLTS (P : IRGraph) : Cslib.LTS MonitorConfig ObservedMsg where
  Tr cfg m cfg' := (irLTS P).Tr cfg (.msg m) cfg'

/-- Characterization of observable transitions in `irLTS`. -/
theorem irLTS_tr_msg_iff (P : IRGraph) (cfg cfg' : MonitorConfig) (m : ObservedMsg) :
    (irLTS P).Tr cfg (.msg m) cfg' ↔
      ∃ s ∈ P.states, s.id = cfg.stateId ∧
        ∃ t ∈ s.transitions,
          t.kind = .comm m.sender m.receiver ∧
          t.label = m.label ∧
          evalRefProp (mergedEnv { localVars := t.payloadVars } m.payload cfg.ctx) t.guard = true ∧
          cfg'.stateId = t.target ∧
          cfg'.ctx =
            applyUpdates (mergedEnv { localVars := t.payloadVars } m.payload cfg.ctx)
              cfg.ctx t.ctxUpdates := by
  rfl

/-- Characterization of internal (`τ`) transitions in `irLTS`. -/
theorem irLTS_tr_tau_iff (P : IRGraph) (cfg cfg' : MonitorConfig) :
    (irLTS P).Tr cfg .tau cfg' ↔
      ∃ s ∈ P.states, s.id = cfg.stateId ∧
        ∃ t ∈ s.transitions,
          t.kind = .internal ∧
          t.payloadVars = [] ∧
          evalRefProp cfg.ctx t.guard = true ∧
          cfg'.stateId = t.target ∧
          cfg'.ctx = applyUpdates cfg.ctx cfg.ctx t.ctxUpdates := by
  rfl

/-- Characterization of transitions in `irFlatLTS`. -/
theorem irFlatLTS_tr_iff (P : IRGraph) (cfg cfg' : MonitorConfig) (m : ObservedMsg) :
    (irFlatLTS P).Tr cfg m cfg' ↔ (irLTS P).Tr cfg (.msg m) cfg' := by
  rfl

/-! ### Executable Monitor Step, Internal Resolution, and `Cslib.LTS` -/

private def emptyPayload : Env := fun _ ↦ 0

/-- Resolve up to `fuel` consecutive internal (`ε` / `"RECUR"`) transitions until reaching a
quiescent state (one with no outgoing internal transition) or rejecting on a failed guard. -/
def resolveInternal (M : SynthesizedMonitor) : ℕ → MonitorConfig → Option MonitorConfig
  | 0, cfg => some cfg
  | fuel + 1, cfg =>
    match M.findState cfg.stateId with
    | none => none
    | some s =>
      match s.transitions.find? fun t ↦ t.kind == .internal with
      | none => some cfg
      | some t =>
        if evalCBool emptyPayload cfg.ctx t.guard then
          resolveInternal M fuel
            { stateId := t.target, ctx := applyCUpdates emptyPayload cfg.ctx t.ctxUpdates }
        else none

@[simp] theorem resolveInternal_zero (M : SynthesizedMonitor) (cfg : MonitorConfig) :
    resolveInternal M 0 cfg = some cfg := by rfl

/-- Single communication step of the synthesized C monitor (`monitor_step`, `main.tex:594-615`)
without trailing internal transition resolution. -/
def monitorStepComm (M : SynthesizedMonitor) (cfg : MonitorConfig) (m : ObservedMsg) :
    Option MonitorConfig :=
  match M.findState cfg.stateId with
  | none => none
  | some s =>
    match s.transitions.find? fun t ↦
        t.kind == .comm m.sender m.receiver && t.label == m.label with
    | none => none
    | some t =>
      if evalCBool m.payload cfg.ctx t.guard then
        some { stateId := t.target, ctx := applyCUpdates m.payload cfg.ctx t.ctxUpdates }
      else none

/-- Full executable monitor step: processes one observed MAVLink message and settles any
trailing internal recursion transitions (bounded by `M.states.length`). -/
def monitorStep (M : SynthesizedMonitor) (cfg : MonitorConfig) (m : ObservedMsg) :
    Option MonitorConfig :=
  match monitorStepComm M cfg m with
  | none => none
  | some nextCfg => resolveInternal M M.states.length nextCfg

/-- Initialize a synthesized monitor at its entry state, settling any leading internal
`μ`-entry transitions. -/
def monitorInit (M : SynthesizedMonitor) (initCtx : Env) : Option MonitorConfig :=
  resolveInternal M M.states.length { stateId := M.entry, ctx := initCtx }

/-- Execute the synthesized monitor across a sequence of observed messages. -/
def monitorRun (M : SynthesizedMonitor) (cfg : MonitorConfig) :
    List ObservedMsg → Option MonitorConfig
  | [] => some cfg
  | m :: rest =>
    match monitorStep M cfg m with
    | none => none
    | some nextCfg => monitorRun M nextCfg rest

@[simp] theorem monitorRun_nil (M : SynthesizedMonitor) (cfg : MonitorConfig) :
    monitorRun M cfg [] = some cfg := by rfl

@[simp] theorem monitorRun_cons (M : SynthesizedMonitor) (cfg : MonitorConfig)
    (m : ObservedMsg) (rest : List ObservedMsg) :
    monitorRun M cfg (m :: rest) =
      match monitorStep M cfg m with
      | none => none
      | some nextCfg => monitorRun M nextCfg rest := by rfl

/-- `Cslib.LTS` induced by the executable synthesized monitor step function `monitorStep`. -/
def monitorLTS (M : SynthesizedMonitor) : Cslib.LTS MonitorConfig ObservedMsg where
  Tr cfg m cfg' := monitorStep M cfg m = some cfg'

/-- Characterization of transitions in `monitorLTS`. -/
theorem monitorLTS_tr_iff (M : SynthesizedMonitor) (cfg cfg' : MonitorConfig) (m : ObservedMsg) :
    (monitorLTS M).Tr cfg m cfg' ↔ monitorStep M cfg m = some cfg' := by
  rfl

/-- Multi-step execution of `monitorRun` corresponds identically to `Cslib.LTS.MTr` in
`monitorLTS`. -/
theorem monitorRun_eq_some_iff_mTr (M : SynthesizedMonitor) (cfg cfg' : MonitorConfig)
    (msgs : List ObservedMsg) :
    monitorRun M cfg msgs = some cfg' ↔ (monitorLTS M).MTr cfg msgs cfg' := by
  induction msgs generalizing cfg with
  | nil =>
    simp [Cslib.LTS.MTr.nil_iff]
  | cons m rest ih =>
    rw [monitorRun_cons, Cslib.LTS.MTr.cons_iff]
    cases hstep : monitorStep M cfg m with
    | none =>
      simp [monitorLTS_tr_iff, hstep]
    | some mid =>
      simp only [monitorLTS_tr_iff, hstep, Option.some.injEq, ih]
      constructor
      · intro h
        exact ⟨mid, rfl, h⟩
      · rintro ⟨s, rfl, h⟩
        exact h

/-! ### Determinism (Check 1, `main.tex:418`) -/

/-- Every synthesized monitor induces a deterministic `Cslib.LTS`. -/
theorem monitorLTS_deterministic (M : SynthesizedMonitor) : (monitorLTS M).Deterministic := by
  refine ⟨fun cfg m cfg₁ cfg₂ h1 h2 ↦ ?_⟩
  rw [monitorLTS_tr_iff] at h1 h2
  exact Option.some.inj (h1.symm.trans h2)

/-- Label Uniqueness (Check 1) implies determinism (`Cslib.LTS.Deterministic`) of `irFlatLTS P`
when state IDs are unique and communication labels are non-`"RECUR"` (`main.tex:418`). -/
theorem irFlatLTS_deterministic {P : IRGraph}
    (hnodup : P.stateIds.Nodup)
    (huniq : checkGraphUniqueLabels P = true)
    (hcomm : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.kind ≠ .internal → t.label ≠ recurLabel) :
    (irFlatLTS P).Deterministic := by
  refine ⟨fun cfg m cfg₁ cfg₂ h1 h2 ↦ ?_⟩
  rw [irFlatLTS_tr_iff, irLTS_tr_msg_iff] at h1 h2
  rcases h1 with ⟨s₁, hs₁, hid₁, t₁, ht₁, hkind₁, hlbl₁, _, hst₁, hctx₁⟩
  rcases h2 with ⟨s₂, hs₂, hid₂, t₂, ht₂, _, hlbl₂, _, hst₂, hctx₂⟩
  have hs_eq : s₁ = s₂ := by
    have hf1 := P.findState_eq_some_of_mem hnodup hs₁
    have hf2 := P.findState_eq_some_of_mem hnodup hs₂
    rw [hid₁] at hf1
    rw [hid₂] at hf2
    exact Option.some.inj (hf1.symm.trans hf2)
  subst hs_eq
  have hrec : t₁.label ≠ recurLabel := hcomm s₁ hs₁ t₁ ht₁ (by simp [hkind₁])
  have ht_eq : t₁ = t₂ :=
    checkGraphUniqueLabels_transition_eq huniq hs₁ ht₁ ht₂ (hlbl₁.trans hlbl₂.symm) hrec
  subst ht_eq
  ext
  · exact hst₁.trans hst₂.symm
  · exact congrFun (hctx₁.trans hctx₂.symm) _

/-! ### Refinement Soundness and Trace Bridge (`main.tex:631-634`) -/

private theorem find?_map_eq_some {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) (b : β)
    (h : (l.map f).find? p = some b) :
    ∃ a ∈ l, f a = b ∧ p (f a) = true := by
  induction l with
  | nil => simp at h
  | cons x rest ih =>
    simp only [List.map_cons, List.find?_cons] at h
    cases hp : p (f x)
    · simp only [hp] at h
      rcases ih h with ⟨a, ha, rfl, hpa⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, rfl, hpa⟩
    · simp only [hp, Option.some.injEq] at h
      exact ⟨x, List.mem_cons_self, h, hp⟩

/-- Refinement soundness of `monitorStepComm` (`main.tex:634`): every accepted communication step
corresponds to a matching transition of `P` whose source refinement predicate holds. -/
theorem monitorStepComm_implies_irLTS {P : IRGraph} {cfg cfg' : MonitorConfig} {m : ObservedMsg}
    (h : monitorStepComm (synthesizeMonitor P) cfg m = some cfg') :
    (irLTS P).Tr cfg (.msg m) cfg' := by
  unfold monitorStepComm at h
  rw [synthesizeMonitor_findState] at h
  cases hfs : P.findState cfg.stateId with
  | none => simp [hfs] at h
  | some s =>
    simp only [hfs, Option.map_some, synthesizeState] at h
    rcases P.mem_of_findState_eq_some hfs with ⟨hs, hid⟩
    cases hft : (s.transitions.map synthesizeTransition).find?
        (fun t ↦ t.kind == .comm m.sender m.receiver && t.label == m.label) with
    | none => simp [hft] at h
    | some st =>
      simp only [hft] at h
      rcases find?_map_eq_some synthesizeTransition _ s.transitions st hft with
        ⟨t, ht, rfl, hpred⟩
      simp only [synthesizeTransition, Bool.and_eq_true, beq_iff_eq] at hpred
      cases hg : evalCBool m.payload cfg.ctx (synthesizeTransition t).guard with
      | false => simp [hg] at h
      | true =>
        simp only [hg, ↓reduceIte, Option.some.injEq] at h
        rw [irLTS_tr_msg_iff]
        refine ⟨s, hs, hid, t, ht, hpred.1, hpred.2, ?_, ?_, ?_⟩
        · simpa [synthesizeTransition, evalCBool_translateProp] using hg
        · rw [← h]
          rfl
        · rw [← h]
          simpa [synthesizeTransition] using
            applyCUpdates_translate { localVars := t.payloadVars } t.ctxUpdates m.payload cfg.ctx

/-- Corollary: `monitorStepComm` never accepts a message payload violating its refinement guard
(`main.tex:634`). -/
theorem monitorStepComm_refinement_sound {P : IRGraph} {cfg cfg' : MonitorConfig}
    {m : ObservedMsg}
    (h : monitorStepComm (synthesizeMonitor P) cfg m = some cfg') :
    ∃ s ∈ P.states, s.id = cfg.stateId ∧
      ∃ t ∈ s.transitions,
        t.kind = .comm m.sender m.receiver ∧
        t.label = m.label ∧
        evalRefProp (mergedEnv { localVars := t.payloadVars } m.payload cfg.ctx)
          t.guard = true := by
  rcases (irLTS_tr_msg_iff P cfg cfg' m).mp (monitorStepComm_implies_irLTS h) with
    ⟨s, hs, hid, t, ht, hkind, hlbl, hguard, _, _⟩
  exact ⟨s, hs, hid, t, ht, hkind, hlbl, hguard⟩

private theorem resolveInternal_succ_cases {P : IRGraph} {fuel : ℕ} {cfg cfg' : MonitorConfig}
    (h : resolveInternal (synthesizeMonitor P) (fuel + 1) cfg = some cfg') :
    ∃ s, P.findState cfg.stateId = some s ∧ s ∈ P.states ∧ s.id = cfg.stateId ∧
      ((cfg' = cfg ∧ ∀ t ∈ s.transitions, t.kind ≠ .internal) ∨
        ∃ t ∈ s.transitions,
          t.kind = .internal ∧
          evalCBool emptyPayload cfg.ctx (synthesizeTransition t).guard = true ∧
          resolveInternal (synthesizeMonitor P) fuel
            { stateId := (synthesizeTransition t).target,
              ctx := applyCUpdates emptyPayload cfg.ctx (synthesizeTransition t).ctxUpdates } =
            some cfg') := by
  unfold resolveInternal at h
  rw [synthesizeMonitor_findState] at h
  cases hfs : P.findState cfg.stateId with
  | none => simp [hfs] at h
  | some s =>
    simp only [hfs, Option.map_some, synthesizeState] at h
    rcases P.mem_of_findState_eq_some hfs with ⟨hs, hid⟩
    refine ⟨s, rfl, hs, hid, ?_⟩
    cases hft : (s.transitions.map synthesizeTransition).find?
        (fun t ↦ t.kind == .internal) with
    | none =>
      simp only [hft, Option.some.injEq] at h
      left
      refine ⟨h.symm, fun t ht hkind ↦ ?_⟩
      have hnone := List.find?_eq_none.mp hft (synthesizeTransition t)
        (List.mem_map.mpr ⟨t, ht, rfl⟩)
      simp [synthesizeTransition, hkind] at hnone
    | some st =>
      simp only [hft] at h
      rcases find?_map_eq_some synthesizeTransition _ s.transitions st hft with
        ⟨t, ht, rfl, hpred⟩
      simp only [synthesizeTransition, beq_iff_eq] at hpred
      cases hg : evalCBool emptyPayload cfg.ctx (synthesizeTransition t).guard with
      | false => simp [hg] at h
      | true =>
        simp only [hg, ↓reduceIte] at h
        exact Or.inr ⟨t, ht, hpred, hg, h⟩

/-- Internal transition soundness: if all internal transitions of `P` have empty `payloadVars`,
every `resolveInternal` execution corresponds to a silent `τ`-sequence `(irLTS P).τSTr`. -/
theorem resolveInternal_implies_τSTr {P : IRGraph}
    (hint : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.kind = .internal → t.payloadVars = [])
    (fuel : ℕ) {cfg cfg' : MonitorConfig}
    (h : resolveInternal (synthesizeMonitor P) fuel cfg = some cfg') :
    (irLTS P).τSTr cfg cfg' := by
  induction fuel generalizing cfg with
  | zero =>
    simp only [resolveInternal_zero, Option.some.injEq] at h
    subst h
    exact Cslib.LTS.τSTr.refl
  | succ k ih =>
    rcases resolveInternal_succ_cases h with ⟨s, _, hs, hid, ⟨rfl, _⟩ | ⟨t, ht, hkind, hg, hnext⟩⟩
    · exact Cslib.LTS.τSTr.refl
    · have hpv : t.payloadVars = [] := hint s hs t ht hkind
      have hstep : (irLTS P).Tr cfg .tau
          { stateId := (synthesizeTransition t).target,
            ctx := applyCUpdates emptyPayload cfg.ctx
              (synthesizeTransition t).ctxUpdates } := by
        rw [irLTS_tr_tau_iff]
        refine ⟨s, hs, hid, t, ht, hkind, hpv, ?_, rfl, ?_⟩
        · simpa [synthesizeTransition, hpv, evalCBool_translateProp, mergedEnv_nil] using hg
        · simpa [synthesizeTransition, hpv, mergedEnv_nil] using
            applyCUpdates_translate { localVars := t.payloadVars } t.ctxUpdates
              emptyPayload cfg.ctx
      exact Relation.ReflTransGen.head hstep (ih hnext)

/-- Single-step trace soundness: every `monitorStep` produces a weak single-message transition
`(irLTS P).SMTr cfg [.msg m] cfg'`. -/
theorem monitorStep_implies_sMTr {P : IRGraph}
    (hint : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.kind = .internal → t.payloadVars = [])
    {cfg cfg' : MonitorConfig} {m : ObservedMsg}
    (h : monitorStep (synthesizeMonitor P) cfg m = some cfg') :
    (irLTS P).SMTr cfg [.msg m] cfg' := by
  unfold monitorStep at h
  cases hcomm : monitorStepComm (synthesizeMonitor P) cfg m with
  | none => simp [hcomm] at h
  | some mid =>
    simp only [hcomm] at h
    have h1 : (irLTS P).Tr cfg (.msg m) mid := monitorStepComm_implies_irLTS hcomm
    have h2 : (irLTS P).τSTr mid cfg' :=
      resolveInternal_implies_τSTr hint (synthesizeMonitor P).states.length h
    have hstr : (irLTS P).STr cfg (.msg m) cfg' :=
      Cslib.LTS.STr.comp ((Cslib.LTS.sTr_τSTr_iff _).mpr Cslib.LTS.τSTr.refl)
        (Cslib.LTS.STr.single h1) ((Cslib.LTS.sTr_τSTr_iff _).mpr h2)
    exact Cslib.LTS.SMTr.stepL hstr (Cslib.LTS.SMTr.refl (irLTS P) cfg')

/-- End-to-end trace soundness (`main.tex:631-634`): every message trace accepted by the
synthesized monitor is a valid weak trace of `irLTS P` (`Cslib.LTS.SMTr`). -/
theorem monitorRun_trace_sound {P : IRGraph}
    (hint : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.kind = .internal → t.payloadVars = [])
    {cfg₀ cfg' : MonitorConfig} {msgs : List ObservedMsg}
    (h : monitorRun (synthesizeMonitor P) cfg₀ msgs = some cfg') :
    (irLTS P).SMTr cfg₀ (msgs.map IRAction.msg) cfg' := by
  induction msgs generalizing cfg₀ with
  | nil =>
    simp only [monitorRun_nil, Option.some.injEq] at h
    subst h
    exact Cslib.LTS.SMTr.refl (irLTS P) cfg₀
  | cons m rest ih =>
    simp only [monitorRun_cons] at h
    cases hstep : monitorStep (synthesizeMonitor P) cfg₀ m with
    | none => simp [hstep] at h
    | some mid =>
      simp only [hstep] at h
      have h1 := monitorStep_implies_sMTr hint hstep
      have h2 := ih h
      simpa using Cslib.LTS.SMTr.comp h1 h2

/-- Refinement soundness of `monitorStep` (`main.tex:634`): any accepted message satisfies the
refinement predicate of a matching transition at `cfg.stateId`. -/
theorem monitorStep_refinement_sound {P : IRGraph} {cfg cfg' : MonitorConfig} {m : ObservedMsg}
    (h : monitorStep (synthesizeMonitor P) cfg m = some cfg') :
    ∃ s ∈ P.states, s.id = cfg.stateId ∧
      ∃ t ∈ s.transitions,
        t.kind = .comm m.sender m.receiver ∧
        t.label = m.label ∧
        evalRefProp (mergedEnv { localVars := t.payloadVars } m.payload cfg.ctx)
          t.guard = true := by
  unfold monitorStep at h
  cases hcomm : monitorStepComm (synthesizeMonitor P) cfg m with
  | none => simp [hcomm] at h
  | some mid => exact monitorStepComm_refinement_sound hcomm

/-! ### Session Fidelity / No Undefined States (Check 4, `main.tex:474, 634`) -/

/-- Check 4 (`checkValid`) guarantees that `validConfig P` is a transition invariant
(`Cslib.LTS.TrInv`) of `irLTS P`. -/
theorem irLTS_validConfig_trInv {P : IRGraph} (hval : checkValid P = true) :
    (irLTS P).TrInv (validConfig P) := by
  have hv := (checkValid_eq_true_iff P).mp hval
  intro cfg act cfg' htr _
  cases act with
  | msg m =>
    rcases (irLTS_tr_msg_iff P cfg cfg' m).mp htr with
      ⟨s, hs, _, t, ht, _, _, _, hst, _⟩
    simpa [validConfig, hst] using hv s hs t ht
  | tau =>
    rcases (irLTS_tr_tau_iff P cfg cfg').mp htr with
      ⟨s, hs, _, t, ht, _, _, _, hst, _⟩
    simpa [validConfig, hst] using hv s hs t ht

/-- Multi-step preservation (`Cslib.LTS.MTrInv`): under Check 4, `irLTS P` never reaches an
undefined state. -/
theorem irLTS_validConfig_mTrInv {P : IRGraph} (hval : checkValid P = true) :
    (irLTS P).MTrInv (validConfig P) :=
  Cslib.LTS.mtrInv_of_trInv (irLTS_validConfig_trInv hval)

private theorem resolveInternal_validConfig {P : IRGraph} (hval : checkValid P = true)
    (fuel : ℕ) {cfg cfg' : MonitorConfig}
    (hcfg : validConfig P cfg)
    (h : resolveInternal (synthesizeMonitor P) fuel cfg = some cfg') :
    validConfig P cfg' := by
  have hv := (checkValid_eq_true_iff P).mp hval
  induction fuel generalizing cfg with
  | zero =>
    simp only [resolveInternal_zero, Option.some.injEq] at h
    exact h ▸ hcfg
  | succ k ih =>
    rcases resolveInternal_succ_cases h with ⟨s, _, hs, _, ⟨rfl, _⟩ | ⟨t, ht, _, _, hnext⟩⟩
    · exact hcfg
    · have hnv : validConfig P
          { stateId := (synthesizeTransition t).target,
            ctx := applyCUpdates emptyPayload cfg.ctx
              (synthesizeTransition t).ctxUpdates } := by
        simpa [validConfig, synthesizeTransition] using hv s hs t ht
      exact ih hnv hnext

/-- Check 4 (`checkValid`) guarantees that `validConfig P` is a transition invariant
(`Cslib.LTS.TrInv`) of the synthesized monitor `monitorLTS (synthesizeMonitor P)`. -/
theorem monitorLTS_validConfig_trInv {P : IRGraph} (hval : checkValid P = true) :
    (monitorLTS (synthesizeMonitor P)).TrInv (validConfig P) := by
  have hv := (checkValid_eq_true_iff P).mp hval
  intro cfg m cfg' htr _
  rw [monitorLTS_tr_iff] at htr
  unfold monitorStep at htr
  cases hcomm : monitorStepComm (synthesizeMonitor P) cfg m with
  | none => simp [hcomm] at htr
  | some mid =>
    simp only [hcomm] at htr
    rcases (irLTS_tr_msg_iff P cfg mid m).mp (monitorStepComm_implies_irLTS hcomm) with
      ⟨s, hs, _, t, ht, _, _, _, hst, _⟩
    have hmid : validConfig P mid := by simpa [validConfig, hst] using hv s hs t ht
    exact resolveInternal_validConfig hval _ hmid htr

/-- Multi-step closedness (`main.tex:474, 634`): under Check 4, the synthesized C monitor never
transitions to an undefined state across arbitrary message sequences. -/
theorem monitorLTS_validConfig_mTrInv {P : IRGraph} (hval : checkValid P = true) :
    (monitorLTS (synthesizeMonitor P)).MTrInv (validConfig P) :=
  Cslib.LTS.mtrInv_of_trInv (monitorLTS_validConfig_trInv hval)

/-! ### Global Progress (Check 3, `main.tex:462, 634`) -/

/-- Structural progress (`main.tex:462, 634`): under Checks 3 and 4, every configuration reachable
in the synthesized monitor from a valid entry state is either terminal (`isEnd = true`) or has at
least one outgoing transition. -/
theorem monitorLTS_reachable_progress {P : IRGraph}
    (hprog : checkProgress P = true)
    (hval : checkValid P = true)
    {cfg₀ cfg' : MonitorConfig} {msgs : List ObservedMsg}
    (hinit : validConfig P cfg₀)
    (hrun : (monitorLTS (synthesizeMonitor P)).MTr cfg₀ msgs cfg') :
    ∃ s ∈ P.states, s.id = cfg'.stateId ∧ (s.isEnd = true ∨ 0 < s.transitions.length) := by
  have hvalid' : validConfig P cfg' := monitorLTS_validConfig_mTrInv hval cfg₀ msgs cfg' hrun hinit
  rcases (P.mem_stateIds_iff cfg'.stateId).mp hvalid' with ⟨s, hs, hid⟩
  exact ⟨s, hs, hid, (checkProgress_eq_true_iff P).mp hprog s hs⟩

/-! ### Bounded Internal Resolution from `ε`-Acyclicity (Check 2, `main.tex:452-457, 625`) -/

/-- Quiescence predicate: a monitor configuration whose current state has no outgoing internal
(`ε`) transitions. -/
def isQuiescent (P : IRGraph) (cfg : MonitorConfig) : Prop :=
  ∃ s, P.findState cfg.stateId = some s ∧ ∀ t ∈ s.transitions, t.kind ≠ .internal

private theorem resolveInternal_steps_chain {P : IRGraph} (hval : checkValid P = true) :
    ∀ (fuel : ℕ) (cfg cfg' : MonitorConfig),
      validConfig P cfg →
      resolveInternal (synthesizeMonitor P) fuel cfg = some cfg' →
      isQuiescent P cfg' ∨
        ∃ path : List StateId,
          path.length = fuel + 1 ∧
          (∀ (hpos : 0 < path.length), path[0] = cfg.stateId) ∧
          (∀ (i : ℕ) (hi : i + 1 < path.length), P.EpsStep path[i] path[i + 1]) ∧
          (∀ x ∈ path, x ∈ P.stateIds)
  | 0, cfg, cfg', hcfg, h => by
    simp only [resolveInternal_zero, Option.some.injEq] at h
    subst h
    right
    refine ⟨[cfg.stateId], rfl, fun _ ↦ rfl, fun i hi ↦ by simp at hi, fun x hx ↦ ?_⟩
    rcases List.mem_singleton.mp hx with rfl
    exact hcfg
  | fuel + 1, cfg, cfg', hcfg, h => by
    have hv := (checkValid_eq_true_iff P).mp hval
    rcases resolveInternal_succ_cases h with ⟨s, hfs, hs, hid, ⟨rfl, hq⟩ | ⟨t, ht, hkind, _, hnext⟩⟩
    · exact Or.inl ⟨s, hfs, hq⟩
    · have hnext_valid : validConfig P
          { stateId := (synthesizeTransition t).target,
            ctx := applyCUpdates emptyPayload cfg.ctx
              (synthesizeTransition t).ctxUpdates } := by
        simpa [validConfig, synthesizeTransition] using hv s hs t ht
      rcases resolveInternal_steps_chain hval fuel _ cfg' hnext_valid hnext with hq | hchain
      · exact Or.inl hq
      · right
        rcases hchain with ⟨path, hlen, hhead, hsteps, hmem⟩
        have hstep0 : P.EpsStep cfg.stateId t.target :=
          (P.epsStep_iff _ _).mpr ⟨s, hs, hid, t, ht, hkind, rfl⟩
        refine ⟨cfg.stateId :: path, by simp [hlen], fun _ ↦ rfl, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            have hpos : 0 < path.length := by omega
            simpa [synthesizeTransition, hhead hpos] using hstep0
          | succ i' =>
            exact hsteps i' (Nat.lt_of_succ_lt_succ hi)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxp
          · exact hcfg
          · exact hmem x hxp

private theorem chain_transGen_of_lt {r : StateId → StateId → Prop} {path : List StateId}
    (hsteps : ∀ (i : ℕ) (hi : i + 1 < path.length), r path[i] path[i + 1])
    {i j : ℕ} (hij : i < j) (hj : j < path.length) :
    Relation.TransGen r path[i] path[j] := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases heq : i = k
    · subst heq
      exact Relation.TransGen.single (hsteps i hj)
    · have hik : i < k := by omega
      have hk : k < path.length := by omega
      exact Relation.TransGen.tail (ih hik hk) (hsteps k hj)

private theorem nodup_length_le_of_subset' {α : Type*} {l₁ l₂ : List α}
    (hnodup : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.nodup_cons] at hnodup
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have htl : ∀ x ∈ tl, x ∈ l₂.erase a := fun x hx ↦
      (List.mem_erase_of_ne (fun (h : x = a) ↦ hnodup.1 (h ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnodup.2 htl
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Termination and bounded work of internal (`ε`) reduction (`main.tex:452-457, 625`):
on any `ε`-acyclic, valid IR graph `P`, bounded internal resolution with fuel `P.states.length`
never exhausts fuel without reaching a quiescent (non-internal) state. -/
theorem resolveInternal_quiescent_of_acyclic {P : IRGraph}
    (hacyc : Relation.Acyclic P.EpsStep)
    (hval : checkValid P = true)
    {cfg cfg' : MonitorConfig}
    (hcfg : validConfig P cfg)
    (h : resolveInternal (synthesizeMonitor P) P.states.length cfg = some cfg') :
    isQuiescent P cfg' := by
  rcases resolveInternal_steps_chain hval P.states.length cfg cfg' hcfg h with hq | hchain
  · exact hq
  · exfalso
    rcases hchain with ⟨path, hlen, _, hsteps, hmem⟩
    have hnodup : path.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      ext
      dsimp only at heq ⊢
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have htr := chain_transGen_of_lt hsteps hlt hj
        rw [heq] at htr
        exact hacyc.irrefl _ htr
      · have htr := chain_transGen_of_lt hsteps hgt hi
        rw [heq] at htr
        exact hacyc.irrefl _ htr
    have hle : path.length ≤ P.states.length := by
      simpa [IRGraph.stateIds_length] using nodup_length_le_of_subset' hnodup hmem
    omega

/-! ### Exact `Cslib.LTS.TraceEq` for Flat Deterministic Monitors (`main.tex:631-634`) -/

private theorem resolveInternal_flat_eq {P : IRGraph}
    (hflat : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.kind ≠ .internal)
    (fuel : ℕ) {cfg : MonitorConfig} (hcfg : validConfig P cfg) :
    resolveInternal (synthesizeMonitor P) fuel cfg = some cfg := by
  cases fuel with
  | zero => rfl
  | succ k =>
    unfold resolveInternal
    rw [synthesizeMonitor_findState]
    rcases P.exists_findState_of_mem_stateIds hcfg with ⟨s, hfs, hs, _⟩
    simp only [hfs, Option.map_some, synthesizeState]
    have hnone : (s.transitions.map synthesizeTransition).find?
        (fun t ↦ t.kind == .internal) = none := by
      rw [List.find?_eq_none]
      intro st hst
      rcases List.mem_map.mp hst with ⟨t, ht, rfl⟩
      simp [synthesizeTransition, hflat s hs t ht]
    simp [hnone]

private theorem find?_eq_some_of_unique {α : Type*} (p : α → Bool) (l : List α) (x : α)
    (hx : x ∈ l) (hpx : p x = true)
    (huniq : ∀ y ∈ l, p y = true → y = x) :
    l.find? p = some x := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.find?_cons]
    cases hpa : p a
    · rcases List.mem_cons.mp hx with rfl | htl
      · simp [hpx] at hpa
      · exact ih htl (fun y hy hpy ↦ huniq y (List.mem_cons_of_mem _ hy) hpy)
    · have ha : a = x := huniq a List.mem_cons_self hpa
      simp [ha]

/-- Exact single-step equivalence between `monitorStep` and `irFlatLTS` on flat, valid,
label-unique IR graphs with unique state identifiers. -/
theorem monitorStep_eq_some_iff_irFlatLTS {P : IRGraph}
    (hnodup : P.stateIds.Nodup)
    (huniq : checkGraphUniqueLabels P = true)
    (hval : checkValid P = true)
    (hflat : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.kind ≠ .internal ∧ t.label ≠ recurLabel)
    (cfg cfg' : MonitorConfig) (m : ObservedMsg) :
    monitorStep (synthesizeMonitor P) cfg m = some cfg' ↔ (irFlatLTS P).Tr cfg m cfg' := by
  have hv := (checkValid_eq_true_iff P).mp hval
  constructor
  · intro h
    unfold monitorStep at h
    cases hcomm : monitorStepComm (synthesizeMonitor P) cfg m with
    | none => simp [hcomm] at h
    | some mid =>
      simp only [hcomm] at h
      have htr : (irFlatLTS P).Tr cfg m mid := monitorStepComm_implies_irLTS hcomm
      rcases (irLTS_tr_msg_iff P cfg mid m).mp htr with ⟨s, hs, _, t, ht, _, _, _, hst, _⟩
      have hmid : validConfig P mid := by simpa [validConfig, hst] using hv s hs t ht
      have hres := resolveInternal_flat_eq (fun s hs t ht ↦ (hflat s hs t ht).1)
        (synthesizeMonitor P).states.length hmid
      rw [hres, Option.some.injEq] at h
      exact h ▸ htr
  · intro htr
    rcases (irLTS_tr_msg_iff P cfg cfg' m).mp htr with
      ⟨s, hs, hid, t, ht, hkind, hlbl, hguard, hst, hctx⟩
    have hfs : P.findState cfg.stateId = some s := by
      rw [← hid]
      exact P.findState_eq_some_of_mem hnodup hs
    have hfind : (s.transitions.map synthesizeTransition).find?
        (fun st ↦ st.kind == .comm m.sender m.receiver && st.label == m.label) =
        some (synthesizeTransition t) := by
      refine find?_eq_some_of_unique _ _ (synthesizeTransition t)
        (List.mem_map.mpr ⟨t, ht, rfl⟩) ?_ ?_
      · simp [synthesizeTransition, hkind, hlbl]
      · intro st hst hp
        rcases List.mem_map.mp hst with ⟨t', ht', rfl⟩
        simp only [synthesizeTransition, Bool.and_eq_true, beq_iff_eq] at hp
        have hrec : t'.label ≠ recurLabel := (hflat s hs t' ht').2
        have hteq : t' = t :=
          checkGraphUniqueLabels_transition_eq huniq hs ht' ht (hp.2.trans hlbl.symm) hrec
        rw [hteq]
    have hcomm : monitorStepComm (synthesizeMonitor P) cfg m = some cfg' := by
      unfold monitorStepComm
      rw [synthesizeMonitor_findState, hfs]
      simp only [Option.map_some, synthesizeState, hfind]
      have hg : evalCBool m.payload cfg.ctx (synthesizeTransition t).guard = true := by
        simpa [synthesizeTransition, evalCBool_translateProp] using hguard
      simp only [hg, ↓reduceIte, Option.some.injEq]
      ext
      · exact hst.symm
      · rw [hctx]
        exact congrFun (by simpa [synthesizeTransition] using
          applyCUpdates_translate { localVars := t.payloadVars } t.ctxUpdates m.payload cfg.ctx) _
    have hvalid' : validConfig P cfg' := by simpa [validConfig, hst] using hv s hs t ht
    unfold monitorStep
    rw [hcomm]
    exact resolveInternal_flat_eq (fun s hs t ht ↦ (hflat s hs t ht).1)
      (synthesizeMonitor P).states.length hvalid'

/-- Exact `Cslib.LTS.TraceEq` between the synthesized flat C monitor and the flat IR graph LTS
on flat, valid, label-unique IR graphs (`main.tex:631-634`). -/
theorem monitorLTS_traceEq_irFlatLTS {P : IRGraph}
    (hnodup : P.stateIds.Nodup)
    (huniq : checkGraphUniqueLabels P = true)
    (hval : checkValid P = true)
    (hflat : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.kind ≠ .internal ∧ t.label ≠ recurLabel)
    (cfg₀ : MonitorConfig) :
    Cslib.LTS.TraceEq (monitorLTS (synthesizeMonitor P)) (irFlatLTS P) cfg₀ cfg₀ := by
  have heq : monitorLTS (synthesizeMonitor P) = irFlatLTS P := by
    ext cfg m cfg'
    exact monitorStep_eq_some_iff_irFlatLTS hnodup huniq hval hflat cfg cfg' m
  rw [heq]

/-! ### Pre-Filter Stage Transparency (`main.tex:627-628`) -/

/-- Platum's O(1) pre-filter wrapper (`main.tex:627-628`): immediately accepts whitelisted
high-rate non-critical telemetry without modifying monitor state, delegating all other messages
to `monitorStep`. -/
def preFilterStep (whitelist : Label → Bool) (M : SynthesizedMonitor) (cfg : MonitorConfig)
    (m : ObservedMsg) : Option MonitorConfig :=
  if whitelist m.label then some cfg else monitorStep M cfg m

/-- Execute the pre-filtered monitor across an interleaved stream of telemetry and critical
protocol messages. -/
def preFilterRun (whitelist : Label → Bool) (M : SynthesizedMonitor) (cfg : MonitorConfig) :
    List ObservedMsg → Option MonitorConfig
  | [] => some cfg
  | m :: rest =>
    match preFilterStep whitelist M cfg m with
    | none => none
    | some nextCfg => preFilterRun whitelist M nextCfg rest

/-- Whitelisted non-critical messages are accepted in O(1) leaving monitor state invariant. -/
@[simp]
theorem preFilterStep_whitelisted (whitelist : Label → Bool) (M : SynthesizedMonitor)
    (cfg : MonitorConfig) {m : ObservedMsg} (hw : whitelist m.label = true) :
    preFilterStep whitelist M cfg m = some cfg := by
  simp [preFilterStep, hw]

/-- Pre-filter transparency (`main.tex:628`): running the pre-filtered monitor on an arbitrary
interleaved telemetry stream produces the exact same outcome and final configuration as running
`monitorRun` on the filtered stream of critical (non-whitelisted) messages. -/
theorem preFilterRun_eq_monitorRun_filter (whitelist : Label → Bool) (M : SynthesizedMonitor)
    (cfg : MonitorConfig) (stream : List ObservedMsg) :
    preFilterRun whitelist M cfg stream =
      monitorRun M cfg (stream.filter fun m ↦ !whitelist m.label) := by
  induction stream generalizing cfg with
  | nil => rfl
  | cons m rest ih =>
    simp only [preFilterRun, preFilterStep, List.filter_cons]
    cases hw : whitelist m.label
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, monitorRun_cons]
      cases hstep : monitorStep M cfg m with
      | none => rfl
      | some nextCfg => exact ih nextCfg
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact ih cfg

end Papers.arxiv_2604_03886

